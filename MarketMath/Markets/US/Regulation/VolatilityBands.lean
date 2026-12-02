import MarketMath.Markets.US.Regulation.LULD
import MarketMath.Markets.US.Regulation.OrderProtection

/-! Regular-hours LULD Plan §§V(A), VI(A). The processor supplies the
eligible transaction sample and the live dissemination and rounding evidence.
These predicates separate the national prevention duty from a venue's
mechanical execution gate. -/

namespace MarketMath.US.Regulation.LULD

open RegNMS

structure Bands where
  lower : Rat
  upper : Rat
  deriving DecidableEq

def Bands.ordered (bands : Bands) : Prop := bands.lower ≤ bands.upper

def Bands.contains (bands : Bands) (price : Rat) : Prop :=
  bands.lower ≤ price ∧ price ≤ bands.upper

def Bands.aggressiveOutside (bands : Bands) (side : QuoteSide) (price : Rat) : Prop :=
  match side with
  | .bid => bands.upper < price
  | .offer => price < bands.lower

def Bands.passiveOutside (bands : Bands) (side : QuoteSide) (price : Rat) : Prop :=
  match side with
  | .bid => price < bands.lower
  | .offer => bands.upper < price

instance (bands : Bands) (side : QuoteSide) (price : Rat) :
    Decidable (bands.aggressiveOutside side price) := by
  cases side <;> unfold Bands.aggressiveOutside <;> infer_instance

instance (bands : Bands) (side : QuoteSide) (price : Rat) :
    Decidable (bands.passiveOutside side price) := by
  cases side <;> unfold Bands.passiveOutside <;> infer_instance

def QuoteObservation.priceBands (quote : QuoteObservation) : Bands :=
  ⟨quote.lowerBand, quote.upperBand⟩

inductive StockTier | one | two
  deriving DecidableEq

/-- Appendix A selects the bucket by the listing market's prior close
or the prescribed reported last sale. A current reference supplies the
percentage-based dollar width. -/
def ordinaryWidth (tier : StockTier) (dailyBasis reference : Rat) : Rat :=
  if dailyBasis < 3 / 4 then min (3 / 20) (reference * (3 / 4))
  else if dailyBasis ≤ 3 then reference / 5
  else match tier with
    | .one => reference / 20
    | .two => reference / 10

def closeWidthMultiplier (hours : RegularHours) (time : Rat) (tier : StockTier)
    (dailyBasis : Rat) : Rat :=
  if hours.closesAt - 1500 ≤ time ∧ time < hours.closesAt ∧ (tier = .one ∨ dailyBasis ≤ 3)
  then 2 else 1

def Bands.unroundedAround (reference width : Rat) : Bands :=
  ⟨reference - width, reference + width⟩

def centPrice (price : Rat) : Prop := ∃ cents : Int, price = (cents : Rat) / 100

def priceDistance (left right : Rat) : Rat := max (left - right) (right - left)

/-- The public Plan overview specifies the nearest penny. Its midpoint
tie convention is not assumed by this relation. -/
def nearestCent (raw rounded : Rat) : Prop :=
  centPrice rounded ∧ ∀ other, centPrice other → priceDistance rounded raw ≤ priceDistance other raw

def Bands.calculatedFrom (published : Bands) (reference width : Rat) : Prop :=
  0 < reference ∧ 0 ≤ width ∧ published.ordered ∧
    let raw := Bands.unroundedAround reference width
    nearestCent raw.lower published.lower ∧ nearestCent raw.upper published.upper

theorem exact_penny_is_a_nearest_penny {price : Rat} (onGrid : centPrice price) :
    nearestCent price price := by
  refine ⟨onGrid, ?_⟩
  intro other _
  simp only [priceDistance, sub_self, max_self]
  rcases le_total price other with above | below
  · exact (sub_nonneg.mpr above).trans (le_max_left _ _)
  · exact (sub_nonneg.mpr below).trans (le_max_right _ _)

/-- Every list element is one eligible transaction, independent of its quantity.
Coverage and the processor's five-minute window belong to the tape adapter. -/
def transactionMean (eligiblePrices : List Rat) : Option Rat :=
  if eligiblePrices.isEmpty then none else
    some (eligiblePrices.foldr (· + ·) 0 / (eligiblePrices.length : Rat))

structure EffectiveReference where
  price : Rat
  effectiveSince : Rat
  deriving DecidableEq

def EffectiveReference.ordinaryUpdate (reference : EffectiveReference)
    (atTime : Rat) (eligiblePrices : List Rat) : EffectiveReference :=
  match transactionMean eligiblePrices with
  | none => reference
  | some proForma =>
      if reference.effectiveSince + 30 ≤ atTime ∧
        reference.price / 100 ≤ max (proForma - reference.price) (reference.price - proForma) then
        ⟨proForma, atTime⟩
      else reference

theorem empty_eligible_sample_keeps_reference (reference : EffectiveReference) (atTime : Rat) :
    reference.ordinaryUpdate atTime [] = reference := rfl

theorem reference_cannot_change_before_thirty_seconds {reference : EffectiveReference}
    {time : Rat} (early : time < reference.effectiveSince + 30) (prices : List Rat) :
    reference.ordinaryUpdate time prices = reference := by
  unfold EffectiveReference.ordinaryUpdate
  split
  · rfl
  · rename_i proForma _
    have notYet : ¬ reference.effectiveSince + 30 ≤ time := not_le_of_gt early
    simp [notYet]

inductive LastSaleEffect
  | updates
  | excludedSolelyForLateOrOddLot
  | doesNotUpdateForOtherReason

structure TradeExclusionEvidence where
  singlePriceAuction : Option SinglePriceSession
  primaryListingExchange : Prop
  lastSaleEffect : LastSaleEffect
  exceptedOrExemptFromRule611 : Prop

def TradeExclusionEvidence.exempt (evidence : TradeExclusionEvidence) : Prop :=
  (evidence.singlePriceAuction.isSome ∧ evidence.primaryListingExchange) ∨
    (evidence.lastSaleEffect = .doesNotUpdateForOtherReason ∧ evidence.exceptedOrExemptFromRule611)

theorem late_or_odd_lot_alone_cannot_exempt_nonauction {evidence : TradeExclusionEvidence}
    (ordinary : evidence.singlePriceAuction = none)
    (effect : evidence.lastSaleEffect = .excludedSolelyForLateOrOddLot) : ¬ evidence.exempt := by
  intro exemption
  rcases exemption with ⟨auction, _⟩ | ⟨otherReason, _⟩
  · rw [ordinary] at auction
    cases auction
  · rw [effect] at otherReason
    cases otherReason

/-- Price prevention under §VI(A)(1) has a written-procedure standard. -/
structure TradePolicyAssessment where
  written : Prop
  established : Prop
  maintained : Prop
  enforced : Prop
  reasonablyDesignedToPreventNonexemptOutsideBandTrades : Prop

def TradePolicyAssessment.compliant (assessment : TradePolicyAssessment) : Prop :=
  assessment.written ∧ assessment.established ∧ assessment.maintained ∧ assessment.enforced ∧
    assessment.reasonablyDesignedToPreventNonexemptOutsideBandTrades

inductive QuoteTreatment | eligible | nonExecutable | limitState | excludedFromBest
  deriving DecidableEq

/-- For a processor quote that would otherwise qualify, the aggressive
out-of-band offer or bid is flagged and excluded from NBB/NBO calculations.
The passive-side and limit-state flags refer to the national best quote. -/
def quoteTreatment (bands : Bands) (side : QuoteSide) (price : Rat) (nationalBest : Bool) :
    QuoteTreatment :=
  if bands.aggressiveOutside side price then .excludedFromBest
  else if nationalBest then
    if bands.passiveOutside side price then .nonExecutable
    else if price = (match side with | .bid => bands.upper | .offer => bands.lower) then .limitState
    else .eligible
  else .eligible

theorem aggressive_quote_is_excluded_from_national_best {bands : Bands} {side : QuoteSide}
    {price : Rat} (outside : bands.aggressiveOutside side price) (nationalBest : Bool) :
    quoteTreatment bands side price nationalBest = .excludedFromBest := by
  simp [quoteTreatment, outside]

end MarketMath.US.Regulation.LULD
