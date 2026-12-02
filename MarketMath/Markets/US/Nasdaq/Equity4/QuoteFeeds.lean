import MarketMath.Markets.US.Nasdaq.Equity4.LimitOrderProtection
import MarketMath.Markets.US.Nasdaq.Equity4.OrdinaryPriority
import Mathlib.Data.Set.Basic

/-! Equity 4 Rule 4759 identifies quote sources and administrative sources.
Source selection, availability, and construction of a usable national reference
are recorded at separate boundaries. -/

namespace MarketMath.Nasdaq.Equity4.Rule4759

open Rule4757

inductive MarketCenter
  | nyseAmerican | nasdaqTexas | nyseNational | finraADF | twentyFourX
  | texasStockExchange | miaxPearl | cboeEDGA | cboeEDGX | ltse
  | nyseTexas | nyse | nyseArca | nasdaq | memx | iex | nasdaqPSX | cboeBYX | cboeBZX
  deriving DecidableEq

/-- Participant codes as printed in the September 16, 2026 Rule 4759 table. -/
def MarketCenter.tableCodes : MarketCenter → List Char
  | .nyseAmerican => ['A']
  | .nasdaqTexas => ['B']
  | .nyseNational => ['C']
  | .finraADF => ['D']
  | .twentyFourX => ['E']
  | .texasStockExchange => ['F']
  | .miaxPearl => ['H']
  | .cboeEDGA => ['J']
  | .cboeEDGX => ['K']
  | .ltse => ['L']
  | .nyseTexas => ['M']
  | .nyse => ['N']
  | .nyseArca => ['P']
  | .nasdaq => ['T', 'Q']
  | .memx => ['U']
  | .iex => ['V']
  | .nasdaqPSX => ['X']
  | .cboeBYX => ['Y']
  | .cboeBZX => ['Z']

inductive QuoteFeed
  | direct (center : MarketCenter)
  | cqsUqdf
  deriving DecidableEq

def primaryQuoteFeed (center : MarketCenter) : QuoteFeed :=
  if center = .finraADF then .cqsUqdf else .direct center

def secondaryQuoteFeed (center : MarketCenter) : Option QuoteFeed :=
  if center = .finraADF then none else some .cqsUqdf

inductive OperatingPhase
  | nonNight
  | operativeNight

/-- The configured comparison, including the exchange's recovery determination,
is supplied as evidence. Lack of this knowledge does not assert a fallback. -/
inductive RelativeLag
  | primaryApplicable
  | delayRequiresFallback
  | undetermined

def quoteSourcePermitted (phase : OperatingPhase) (center : MarketCenter)
    (comparison : RelativeLag) (source : QuoteFeed) : Prop :=
  match phase, comparison with
  | .operativeNight, _ => source = .cqsUqdf
  | .nonNight, .primaryApplicable => source = primaryQuoteFeed center
  | .nonNight, .delayRequiresFallback => secondaryQuoteFeed center = some source
  | .nonNight, .undetermined =>
      source = primaryQuoteFeed center ∨ secondaryQuoteFeed center = some source

theorem operative_night_uses_only_sip {center : MarketCenter} {lag : RelativeLag} {feed : QuoteFeed}
    (selected : quoteSourcePermitted .operativeNight center lag feed) : feed = .cqsUqdf := selected

theorem resolved_delay_returns_to_primary {center : MarketCenter} {feed : QuoteFeed}
    (selected : quoteSourcePermitted .nonNight center .primaryApplicable feed) :
    feed = primaryQuoteFeed center := selected

theorem adf_has_no_quote_fallback (feed : QuoteFeed) :
    ¬ quoteSourcePermitted .nonNight .finraADF .delayRequiresFallback feed := by
  intro selected
  change (none : Option QuoteFeed) = some feed at selected
  cases selected

inductive AdministrativeFeed
  | sip
  | direct (center : MarketCenter)

def primaryAdministrativeFeed : AdministrativeFeed := .sip

def secondaryAdministrativeFeed (center : MarketCenter) (directAvailable : Bool) :
    Option AdministrativeFeed :=
  if directAvailable then some (.direct center) else none

inductive SideReading
  | unobserved
  | confirmedNoQuote
  | eligiblePrice (price : Rat)

/-- Candidate prices for one instrument. Membership covers qualifying market
centers and their selected, normalized venue-best reports. -/
structure SelectedSnapshot where
  phase : OperatingPhase
  eligibleCenter : Set MarketCenter
  relativeLag : MarketCenter → RelativeLag
  source : MarketCenter → QuoteFeed
  read : MarketCenter → QuoteFeed → Side → SideReading

def SelectedSnapshot.usesAuthorizedSources (snapshot : SelectedSnapshot) : Prop :=
  ∀ ⦃center⦄, center ∈ snapshot.eligibleCenter →
    quoteSourcePermitted snapshot.phase center (snapshot.relativeLag center) (snapshot.source center)

def SelectedSnapshot.quotePrices (snapshot : SelectedSnapshot) (side : Side) : Set Rat :=
  {price | ∃ center ∈ snapshot.eligibleCenter,
    snapshot.read center (snapshot.source center) side = .eligiblePrice price}

def SelectedSnapshot.nationalSide (snapshot : SelectedSnapshot) (side : Side)
    (reported : Option Rat) : Prop :=
  snapshot.usesAuthorizedSources ∧
  (∀ ⦃center⦄, center ∈ snapshot.eligibleCenter →
    snapshot.read center (snapshot.source center) side ≠ .unobserved) ∧
  match reported with
  | none => ∀ price, price ∉ snapshot.quotePrices side
  | some best => best ∈ snapshot.quotePrices side ∧
      ∀ price ∈ snapshot.quotePrices side, ¬ betterPrice side price best

theorem observed_national_side_unique {snapshot : SelectedSnapshot} {side : Side}
    {left right : Option Rat} (l : snapshot.nationalSide side left)
    (r : snapshot.nationalSide side right) : left = right := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some price => exact (l.2.2 price r.2.2.1).elim
  | some x =>
    cases right with
    | none => exact (r.2.2 x l.2.2.1).elim
    | some y =>
      have noBetterLeft := l.2.2.2 y r.2.2.1
      have noBetterRight := r.2.2.2 x l.2.2.1
      congr 1
      cases side with
      | buy => exact le_antisymm (le_of_not_gt noBetterRight) (le_of_not_gt noBetterLeft)
      | sell => exact le_antisymm (le_of_not_gt noBetterLeft) (le_of_not_gt noBetterRight)

theorem incomplete_quote_side_has_no_reference {snapshot : SelectedSnapshot} {side : Side}
    {reported : Option Rat} {center : MarketCenter} (eligible : center ∈ snapshot.eligibleCenter)
    (unknown : snapshot.read center (snapshot.source center) side = .unobserved) :
    ¬ snapshot.nationalSide side reported :=
  fun determined => determined.2.1 eligible unknown

/-- The LOP check uses the contra-side national price from this snapshot. -/
def SelectedSnapshot.bindsLOPReference (snapshot : SelectedSnapshot) (entry : LOPEntry) : Prop :=
  match entry.side with
  | .buy => snapshot.nationalSide .sell entry.nationalOffer
  | .sell => snapshot.nationalSide .buy entry.nationalBid

def SelectedSnapshot.bindsNBBO (snapshot : SelectedSnapshot) (quote : TwoSidedNBBO Rat) : Prop :=
  snapshot.nationalSide .buy (some quote.bestBid) ∧
    snapshot.nationalSide .sell (some quote.bestOffer)

universe q t

/-- Attribution on one side and recipient. Equal prices use displayed size
and then reception order at the processor or aggregator under Rule 600(b)(60). -/
structure AttributedQuote (Size : Type q) (Reception : Type t) where
  center : MarketCenter
  price : Rat
  size : Size
  received : Reception

def attributedPrecedes {Size : Type q} {Reception : Type t} [LT Size] [LT Reception]
    (side : Side) (candidate other : AttributedQuote Size Reception) : Prop :=
  betterPrice side candidate.price other.price ∨
    (candidate.price = other.price ∧
      (other.size < candidate.size ∨
        (candidate.size = other.size ∧ candidate.received < other.received)))

def attributedNationalBest {Size : Type q} {Reception : Type t} [LT Size] [LT Reception]
    (side : Side) (available : Set (AttributedQuote Size Reception))
    (best : AttributedQuote Size Reception) : Prop :=
  best ∈ available ∧ ∀ candidate ∈ available, ¬ attributedPrecedes side candidate best

theorem attributed_selection_has_best_price {Size : Type q} {Reception : Type t}
    [LT Size] [LT Reception] {side : Side} {available : Set (AttributedQuote Size Reception)}
    {best : AttributedQuote Size Reception} (selected : attributedNationalBest side available best) :
    ∀ candidate ∈ available, ¬ betterPrice side candidate.price best.price :=
  fun candidate present better => selected.2 candidate present (Or.inl better)

end MarketMath.Nasdaq.Equity4.Rule4759
