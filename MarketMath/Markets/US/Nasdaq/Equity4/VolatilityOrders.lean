import MarketMath.Markets.US.Regulation.VolatilityBands
import MarketMath.Markets.US.Nasdaq.Equity4.OrderUnits
import MarketMath.Markets.US.Nasdaq.Equity4.Routing

/-! Equity 4 Rule 4120(b)(1)(C)(ii)(e). The order and its applicable
price bands denote the same security at the named venue event. -/

namespace MarketMath.Nasdaq.Equity4.Rule4120

open US.RegNMS US.Regulation.LULD Rule4763

def quoteSide : Rule4757.Side → QuoteSide
  | .buy => .bid
  | .sell => .offer

/-- Closest permissible price on the aggressive side, preserving the
order's limit. Passive out-of-band orders can remain priced as entered. -/
def limitAtBand (bands : Bands) (side : QuoteSide) (price : Rat) : Rat :=
  match side with
  | .bid => min price bands.upper
  | .offer => max price bands.lower

theorem limit_at_band_is_never_aggressively_outside (bands : Bands) (side : QuoteSide) (price : Rat) :
    ¬ bands.aggressiveOutside side (limitAtBand bands side price) := by
  cases side with
  | bid => exact not_lt_of_ge (min_le_right _ _)
  | offer => exact not_lt_of_ge (le_max_right _ _)

theorem aggressive_limit_reprices_exactly_to_band {bands : Bands} {side : QuoteSide} {price : Rat}
    (outside : bands.aggressiveOutside side price) :
    limitAtBand bands side price = (match side with | .bid => bands.upper | .offer => bands.lower) := by
  cases side with
  | bid => exact min_eq_right (le_of_lt outside)
  | offer => exact max_eq_right (le_of_lt outside)

inductive Protocol | ouch | flite | rash | fix

structure RepricingAttributes where
  managedPegging : Bool
  discretionary : Bool
  reserve : Bool

def RepricingAttributes.hasSpecialAttribute (attributes : RepricingAttributes) : Bool :=
  attributes.managedPegging || attributes.discretionary || attributes.reserve

inductive RepricingMode | entryOnly | repeatable
  deriving DecidableEq

/-- Scope of the two protocol subparagraphs. A special-attribute FLITE
order needs independent admissibility or treatment evidence. -/
def repricingMode (protocol : Protocol) (attributes : RepricingAttributes) : Option RepricingMode :=
  match protocol with
  | .rash | .fix => some .repeatable
  | .ouch => some (if attributes.hasSpecialAttribute then .repeatable else .entryOnly)
  | .flite => if attributes.hasSpecialAttribute then none else some .entryOnly

inductive OrderTreatment | retain | cancel | reprice (price : Rat)
  deriving DecidableEq

inductive PortTreatment | keep | cancel
  deriving DecidableEq

def PortTreatment.result : PortTreatment → OrderTreatment
  | .keep => .retain
  | .cancel => .cancel

structure ResidentLimit where
  side : QuoteSide
  originalPrice : Rat
  residentPrice : Rat
  previouslySlidUnderLULD : Prop
  protocol : Protocol
  attributes : RepricingAttributes
  passiveMovePortTreatment : PortTreatment

/-- This relation covers adjustments mandated or permitted by the stated
band-move triggers. It leaves price movements outside those triggers to
other venue rules. -/
def ResidentLimit.handlesBandMove (order : ResidentLimit) (bands : Bands)
    (treatment : OrderTreatment) : Prop :=
  bands.ordered ∧
    match repricingMode order.protocol order.attributes with
    | none => False
    | some .entryOnly =>
        order.previouslySlidUnderLULD ∧
        ((bands.aggressiveOutside order.side order.residentPrice ∧ treatment = .cancel) ∨
          (bands.passiveOutside order.side order.residentPrice ∧
            treatment = order.passiveMovePortTreatment.result))
    | some .repeatable =>
        (bands.aggressiveOutside order.side order.residentPrice ∨
          (order.previouslySlidUnderLULD ∧ bands.passiveOutside order.side order.residentPrice)) ∧
        treatment = .reprice (limitAtBand bands order.side order.originalPrice)

theorem entry_only_slid_order_cannot_reprice_on_band_move {order : ResidentLimit} {bands : Bands}
    {price : Rat} (mode : repricingMode order.protocol order.attributes = some .entryOnly) :
    ¬ order.handlesBandMove bands (.reprice price) := by
  intro move
  have branch := move.2
  rw [mode] at branch
  rcases branch.2 with ⟨_, conflict⟩ | ⟨_, conflict⟩
  · cases conflict
  · cases port : order.passiveMovePortTreatment <;> simp [port, PortTreatment.result] at conflict

theorem repeatable_repricing_preserves_entered_limit {order : ResidentLimit} {bands : Bands} {price : Rat}
    (mode : repricingMode order.protocol order.attributes = some .repeatable)
    (move : order.handlesBandMove bands (.reprice price)) :
    (match order.side with
      | .bid => price ≤ order.originalPrice
      | .offer => order.originalPrice ≤ price) := by
  have branch := move.2
  rw [mode] at branch
  have result := OrderTreatment.reprice.inj branch.2
  rw [result]
  cases order.side with
  | bid => exact min_le_left _ _
  | offer => exact le_max_left _ _

inductive RemainderClass | immediateOrCancel | marketOtherTimeInForce
inductive RemainderTreatment | cancel | post (price : Rat)
  deriving DecidableEq

/-- A completed execution attempt with positive quantity still unable to
execute within the bands. The considered matching attempt is external. -/
def remainderTreatment (bands : Bands) (side : QuoteSide) : RemainderClass → RemainderTreatment
  | .immediateOrCancel => .cancel
  | .marketOtherTimeInForce => .post (match side with | .bid => bands.upper | .offer => bands.lower)

inductive AuctionOrderScope | onClose | haltAuction | other

def AuctionOrderScope.allowsBandTreatment (scope : AuctionOrderScope) (treatment : OrderTreatment) : Prop :=
  match scope with
  | .onClose | .haltAuction => treatment = .retain
  | .other => True

theorem close_or_halt_order_survives_band_treatment
    {scope : AuctionOrderScope} {treatment : OrderTreatment}
    (special : scope = .onClose ∨ scope = .haltAuction)
    (allowed : scope.allowsBandTreatment treatment) : treatment = .retain := by
  rcases special with rfl | rfl <;> exact allowed

def shortRepricing (bands : Bands) (units : SecurityUnits) (short : RestrictionView)
    (snapshot : Rule4759.SelectedSnapshot) (mark : SaleMark) (before after : Rat) : Prop :=
  bands.ordered ∧ mark = .shortSale ∧ short.operates ∧ before < bands.lower ∧
    short.bindsSelectedBid snapshot ∧
    ∃ bid, short.nationalBid = some bid ∧ units.tickScheduleGovernsShortRepricing bid ∧
      short.minIncrement = units.priceSchedule.increment bid ∧
      after = max bands.lower (permittedPrice bid short.minIncrement)

theorem luld_short_repricing_respects_lower_band_and_permitted_price
    {bands : Bands} {units : SecurityUnits} {short : RestrictionView}
    {snapshot : Rule4759.SelectedSnapshot} {mark : SaleMark} {before after : Rat}
    (repriced : shortRepricing bands units short snapshot mark before after) :
    bands.lower ≤ after ∧ ∃ bid, short.nationalBid = some bid ∧
      permittedPrice bid short.minIncrement ≤ after := by
  obtain ⟨_, _, _, _, _, bid, observed, _, _, rfl⟩ := repriced
  exact ⟨le_max_left _ _, bid, observed, le_max_right _ _⟩

inductive RouteInstruction
  | rule4758 (strategy : Rule4758.Strategy)
  | dotz
  deriving DecidableEq

def RouteInstruction.baseStrategy : RouteInstruction → Rule4758.Strategy
  | .rule4758 strategy => strategy
  | .dotz => .doti

def RouteInstruction.allowsDestination (instruction : RouteInstruction)
    (destination : Rule4758.DestinationClass) : Prop :=
  instruction = .dotz → destination ≠ .nasdaqTexasEquities

def RouteInstruction.quoteGuardException : RouteInstruction → Prop
  | .rule4758 .directed | .rule4758 .doti | .dotz => True
  | _ => False

inductive AwayContraQuote | unobserved | observedAbsent | observed (price : Rat)

def AwayContraQuote.allowsOrdinaryRoute (quote : AwayContraQuote) (bands : Bands)
    (orderSide : QuoteSide) : Prop :=
  match quote with
  | .unobserved => False
  | .observedAbsent => True
  | .observed price => ¬ bands.aggressiveOutside orderSide price

structure RouteCheck where
  instruction : RouteInstruction
  instructionAuthorizedForEvent : Prop
  destination : Rule4758.DestinationClass
  side : QuoteSide
  awayContra : AwayContraQuote
  limitBeforeRoute : Option Rat
  routedLimit : Option Rat

def RouteCheck.clears (route : RouteCheck) (bands : Bands) : Prop :=
  bands.ordered ∧ route.instructionAuthorizedForEvent ∧
    (route.instruction.quoteGuardException ∨ route.awayContra.allowsOrdinaryRoute bands route.side) ∧
    route.routedLimit = route.limitBeforeRoute.map (limitAtBand bands route.side)

theorem ordinary_route_cannot_face_aggressively_outside_contra {route : RouteCheck} {bands : Bands}
    {price : Rat} (clears : route.clears bands)
    (ordinary : ¬ route.instruction.quoteGuardException) (contra : route.awayContra = .observed price) :
    ¬ bands.aggressiveOutside route.side price := by
  have guard := clears.2.2.1.resolve_left ordinary
  rw [contra] at guard
  exact guard

theorem routed_priced_interest_respects_aggressive_band_even_with_quote_guard_exception
    {route : RouteCheck} {bands : Bands} {price : Rat}
    (clears : route.clears bands) (priced : route.routedLimit = some price) :
    ¬ bands.aggressiveOutside route.side price := by
  cases entered : route.limitBeforeRoute with
  | none =>
      have impossible := priced.symm.trans clears.2.2.2
      rw [entered] at impossible
      cases impossible
  | some original =>
      have result := priced.symm.trans clears.2.2.2
      rw [entered] at result
      rw [Option.some.inj result]
      exact limit_at_band_is_never_aggressively_outside bands route.side original

end MarketMath.Nasdaq.Equity4.Rule4120
