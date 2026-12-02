import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-! Public routing constraints of Nasdaq Equity 4 Rule 4758(a)(1)(A).
The actual routing table, order eligibility and venue availability are inputs. -/

namespace MarketMath.Nasdaq.Equity4.Rule4758

inductive Strategy
  | dot | doti | stgy | skny | scan | skip | tfty | rfty | mopp | save | solv
  | directed | list | lsty | cart | qdrk | qcst | mopb | scar | midp | userSpecific
  deriving DecidableEq

inductive DestinationClass
  | nasdaq | nasdaqTexasEquities | nasdaqPSX | nyse | nyseAmerican | other
  deriving DecidableEq

structure DestinationAssessment where
  facility : DestinationClass
  accessible : Prop
  automatedTradingCenter : Prop
  affiliateFacility : Prop
  postsProtectedQuotations : Prop
  selectedExchangeForQCST : Prop
  supportsMidpointOrders : Prop
  onTableFor : Strategy → Prop

def DestinationAssessment.permittedAffiliate (destination : DestinationAssessment)
    (checkedSystemFirst : Prop) : Prop :=
  destination.affiliateFacility →
    checkedSystemFirst ∨ destination.facility = .nasdaqTexasEquities ∨
      destination.facility = .nasdaqPSX

/-- Constraints on a destination chosen during a table stage. Named primary-market,
directed, and later lock/cross stages have separate conditions. -/
def DestinationAssessment.allowedByTable (destination : DestinationAssessment)
    (strategy : Strategy) : Prop :=
  let tableStrategy := match strategy with
    | .skny => Strategy.stgy
    | .skip => Strategy.scan
    | _ => strategy
  destination.accessible ∧ destination.onTableFor tableStrategy ∧
    match strategy with
    | .skny | .skip => destination.postsProtectedQuotations
    | .qdrk => ¬ destination.postsProtectedQuotations
    | .qcst => ¬ destination.postsProtectedQuotations ∨ destination.selectedExchangeForQCST
    | .mopp | .mopb => destination.postsProtectedQuotations
    | .scar => destination.facility = .nasdaqTexasEquities ∨ destination.facility = .nasdaqPSX
    | .midp => destination.supportsMidpointOrders
    | _ => True

def DestinationAssessment.allowedDirected {Center : Type*} (destination : DestinationAssessment)
    (requested actual : Center) : Prop :=
  actual = requested ∧ destination.facility ≠ .nasdaq ∧ destination.automatedTradingCenter ∧
    destination.permittedAffiliate False

/-- The clock is a common monotone intraday time coordinate in seconds.
The early-close flag and close instant are session evidence. -/
def lateClosingOnly (earlyClose : Bool) (atTime closeTime : Rat) : Prop :=
  if earlyClose then closeTime - 900 ≤ atTime else (15 * 60 * 60 + 45 * 60 : Rat) ≤ atTime

def listClosingWindow (atTime closeTime : Rat) : Prop :=
  closeTime - 120 ≤ atTime ∧ atTime < closeTime

/-- Clause governing a booked order when another center subsequently locks or crosses it.
The assessed access and lock/cross facts must be supplied at the event. A false result
does not govern routes whose trigger is an auction or a change in the NBBO midpoint. -/
def lockCrossReroutes (strategy : Strategy) (accessible lockedOrCrossed primaryOpened : Prop)
    (atTime closeTime : Rat) : Prop :=
  accessible ∧ lockedOrCrossed ∧
    match strategy with
    | .stgy | .skny | .solv => True
    | .lsty => primaryOpened ∧ atTime < closeTime - 120
    | _ => False

theorem skip_table_destination_must_post_protected {destination : DestinationAssessment}
    (allowed : destination.allowedByTable .skip) :
    destination.postsProtectedQuotations := allowed.2.2

theorem skip_table_destination_uses_scan_table {destination : DestinationAssessment}
    (allowed : destination.allowedByTable .skip) :
    destination.onTableFor .scan := allowed.2.1

theorem directed_affiliate_requires_named_facility {Center : Type*}
    {destination : DestinationAssessment} {requested actual : Center}
    (allowed : destination.allowedDirected requested actual)
    (affiliate : destination.affiliateFacility) :
    destination.facility = .nasdaqTexasEquities ∨ destination.facility = .nasdaqPSX :=
  (allowed.2.2.2 affiliate).resolve_left id

theorem list_closing_cutoff_blocks_lsty_lock_reroute
    {accessible lockedOrCrossed primaryOpened : Prop} {atTime closeTime : Rat}
    (inWindow : listClosingWindow atTime closeTime) :
    ¬ lockCrossReroutes .lsty accessible lockedOrCrossed primaryOpened atTime closeTime :=
  fun route => (not_lt_of_ge inWindow.1) route.2.2.2

/-- The protected-size cap applies to each quote; the sum of eligible protected
sizes for MOPB is assessed at entry from the applicable quote snapshot. -/
def displayedSizeRoute (protectedQuote : Prop) (displayed routed : Nat) : Prop :=
  protectedQuote ∧ 0 < routed ∧ routed ≤ displayed

def mopbEntryCancels (orderSize protectedDisplayedTotal : Nat) : Prop :=
  orderSize < protectedDisplayedTotal

inductive Side | buy | sell
inductive MIDPTimeInForce | marketHoursDay | immediateOrCancel | other
  deriving DecidableEq

def midpEligible (nonDisplayed midpointPegged crossFlag : Prop) (tif : MIDPTimeInForce) : Prop :=
  nonDisplayed ∧ midpointPegged ∧ ¬ crossFlag ∧ (tif = .marketHoursDay ∨ tif = .immediateOrCancel)

def midpAwayLimit : Side → Rat → Rat → Option Rat → Rat
  | .buy, _, nbo, entered => entered.elim nbo (min nbo)
  | .sell, nbb, _, entered => entered.elim nbb (max nbb)

def midpLimitPrecludesRoute (side : Side) (nbb nbo : Rat) (entered : Option Rat) : Prop :=
  ∃ price, entered = some price ∧
    match side with
    | .buy => price < (nbb + nbo) / 2
    | .sell => (nbb + nbo) / 2 < price

def midpBelowMinimum (remaining : Nat) (minimum : Option Nat) : Prop :=
  ∃ threshold, minimum = some threshold ∧ remaining < threshold

theorem midp_buy_never_raises_entered_limit (nbb nbo entered : Rat) :
    midpAwayLimit .buy nbb nbo (some entered) ≤ entered := min_le_right _ _

theorem midp_sell_never_lowers_entered_limit (nbb nbo entered : Rat) :
    entered ≤ midpAwayLimit .sell nbb nbo (some entered) := le_max_right _ _

inductive RouteStage | beforeSending | sentAway
inductive RiskResponse | reject | seekCancellation

/-- The NES determination depends on its applicable market-access procedures.
This obligation records the response without treating a request as a final state. -/
def requiredRiskResponse (deemedViolative : Prop) : RouteStage → RiskResponse → Prop
  | .beforeSending, .reject | .sentAway, .seekCancellation => deemedViolative
  | _, _ => False

theorem pre_route_rejection_requires_pre_send_stage {deemedViolative : Prop} :
    ¬ requiredRiskResponse deemedViolative .sentAway .reject := id

end MarketMath.Nasdaq.Equity4.Rule4758
