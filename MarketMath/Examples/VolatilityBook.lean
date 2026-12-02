import MarketMath.Examples.SpecialClosing

namespace MarketMath.Examples.VolatilityBook

open Nasdaq.Equity4 Nasdaq.Equity4.Rule4120 US.Regulation.LULD

def publishedBands : Bands := ⟨9, 11⟩

theorem exact_one_percent_reference_update_at_thirty_seconds :
    (EffectiveReference.mk 100 0).ordinaryUpdate 30 [100, 102] = ⟨101, 30⟩ := by
  decide +kernel

theorem tier_two_exact_three_uses_doubled_width_at_1535 :
    closeWidthMultiplier ⟨34200, 57600⟩ 56100 .two 3 * ordinaryWidth .two 3 (5 / 2) = 1 := by
  decide +kernel

def ordersWithoutSpecialAttributes : RepricingAttributes := ⟨false, false, false⟩

def previouslySlidOUCH : ResidentLimit :=
  ⟨.bid, 12, 11, True, .ouch, ordersWithoutSpecialAttributes, .keep⟩

theorem tightening_cancels_slid_ouch_but_reprices_fix :
    previouslySlidOUCH.handlesBandMove ⟨9, 10⟩ .cancel ∧
      { previouslySlidOUCH with protocol := .fix }.handlesBandMove ⟨9, 10⟩ (.reprice 10) := by
  have ordered : (9 : Rat) ≤ 10 := by decide +kernel
  have outside : (10 : Rat) < 11 := by decide +kernel
  refine ⟨⟨ordered, trivial, Or.inl ⟨outside, rfl⟩⟩, ⟨ordered, Or.inl outside, ?_⟩⟩
  change OrderTreatment.reprice 10 = .reprice (min 12 10)
  decide +kernel

def closingBandEvidence : MarketEvidence WitnessOrder where
  bands _ := .effective publishedBands
  tradingPauseInForce _ := False
  nasdaqIsPrimaryListingExchange _ := True
  lastSaleEffect _ _ := .updates
  rule611ExceptedOrExempt _ _ := False
  closeOrHaltOrderScope _ _ := .other
  pricedInterestObserved _ _ _ _ := True
  residentTermsObserved _ _ _ := True
  bandLimitedAttempt _ order _ _ shares := order = false ∧ shares = 7

def ordinaryUnits : UnitSensitiveEvidence WitnessOrder where
  book := issuerBookEvidence
  units _ := ⟨none, .beforeAmendment, True, fun _ => False, fun _ => True⟩
  ordinaryShortRepriceApplies _ _ := False

def unfilledBook : BookState WitnessOrder where
  quantity _ _ := 7
  restingRank _ _ := none

def canceledBook : BookState WitnessOrder where
  quantity _ order := if order then 7 else 0
  restingRank _ _ := none

theorem ioc_band_remainder_on_integrated_book_preserves_other_order :
    let candidate : OpenSystem (BookState WitnessOrder) Unit (Action WitnessOrder) :=
      ⟨fun _ _ _ _ => True⟩
    let auction : OpenSystem (QuantityBook WitnessOrder (fun _ => Nat)) Unit (Auction.Action WitnessOrder) :=
      ⟨fun _ _ _ _ => False⟩
    let ordinary : OpenSystem (QuantityBook WitnessOrder (fun _ => Nat)) Unit (UnitSensitiveAction WitnessOrder) :=
      ⟨fun _ _ _ _ => False⟩
    (withVolatilityBookRules candidate auction ordinary (fun _ _ => ordinaryUnits)
      (fun _ _ => closingBandEvidence)).step unfilledBook ()
        (.unfilledRemainder (security := ()) false .bid .immediateOrCancel 8 .cancel) canceledBook ∧
      canceledBook.quantity () true = 7 := by
  refine ⟨⟨trivial, publishedBands, rfl, ?_, rfl, by decide, ⟨rfl, rfl⟩, rfl,
    rfl, rfl, ?_, ?_⟩, rfl⟩
  · change (9 : Rat) ≤ 11
    decide +kernel
  · intro security order outside
    cases security
    cases order
    · exact (outside rfl).elim
    · rfl
  · intro _ _ _
    rfl

def protectedOfferAtUpperBand : RouteCheck :=
  ⟨.rule4758 .scan, True, .nyse, .bid, .observed 11, some 12, some 11⟩

def reserved : Rule4758.Lot Unit Nat := ⟨.ready, 3, 0, 0, 0⟩

theorem scan_sends_reserved_lot_at_exact_band_with_clipped_limit :
    routedLotStepWithBands (security := ()) false .scan reserved
      { reserved with location := .away () } unfilledBook.quantity unfilledBook.quantity
        (.effective publishedBands) (fun _ => protectedOfferAtUpperBand) (.send ()) := by
  refine ⟨⟨⟨rfl, by decide, rfl⟩, rfl⟩, rfl, ?_, ?_, trivial, Or.inr ?_, ?_⟩
  · intro impossible
    cases impossible
  · change (9 : Rat) ≤ 11
    decide +kernel
  · change ¬ (11 : Rat) < 11
    exact lt_irrefl _
  · change some (11 : Rat) = some (min 12 11)
    decide +kernel

end MarketMath.Examples.VolatilityBook
