import MarketMath.Markets.US.Nasdaq.Equity4.QuoteFeeds
import MarketMath.Time.BusinessDays

/-! Equity 4 Rule 4763, version operative July 10, 2026.
Market, calendar, quotation and order evidence refer to the same security. -/

namespace MarketMath.Nasdaq.Equity4.Rule4763

open Rule4757 Rule4759

inductive OpeningProgress
  | beforeApplicableOpening
  | openingCrossCompleted
  | tradingStartedWithoutCross

def OpeningProgress.allowsTriggerTest : OpeningProgress → Prop
  | .beforeApplicableOpening => False
  | .openingCrossCompleted | .tradingStartedWithoutCross => True

inductive PriorDayPrice
  | closingPrice (price : Rat)
  | didNotTrade (lastReportedSaleOnEarlierTradingDay : Rat)
  | unobserved

def PriorDayPrice.triggerReference : PriorDayPrice → Option Rat
  | .closingPrice price | .didNotTrade price => some price
  | .unobserved => none

def listingMarketTrigger (covered nasdaqIsListingMarket : Prop)
    (opening : OpeningProgress) (priorDay : PriorDayPrice) (execution : Rat) : Prop :=
  covered ∧ nasdaqIsListingMarket ∧ opening.allowsTriggerTest ∧
    ∃ closing, priorDay.triggerReference = some closing ∧ execution ≤ (9 / 10 : Rat) * closing

theorem trigger_test_requires_opening {covered listing : Prop} {prior : PriorDayPrice} {price : Rat} :
    ¬ listingMarketTrigger covered listing .beforeApplicableOpening prior price :=
  fun triggered => triggered.2.2.1

structure LiftEvidence where
  nasdaqIsListingMarket : Prop
  triggeringExecutionFoundClearlyErroneousByNasdaq : Prop
  listingMarketInformedByExchangeOrSROOfErroneousTriggerExecution : Prop
  wrongPriorCloseInSystemCausedWrongTrigger : Prop
  priorCloseCorrected : Prop

def earlyLiftAuthorized (evidence : LiftEvidence) : Prop :=
  evidence.nasdaqIsListingMarket ∧
    (evidence.triggeringExecutionFoundClearlyErroneousByNasdaq ∨
      evidence.listingMarketInformedByExchangeOrSROOfErroneousTriggerExecution ∨
      (evidence.wrongPriorCloseInSystemCausedWrongTrigger ∧ evidence.priorCloseCorrected))

def notifyAwayListingMarketOfErroneousTrigger (evidence : LiftEvidence) : Prop :=
  ¬ evidence.nasdaqIsListingMarket ∧ evidence.triggeringExecutionFoundClearlyErroneousByNasdaq

universe d t

structure ShortSalePeriod (Day : Type d) (Instant : Type t) where
  triggerDay : Day
  triggerEffectiveAt : Instant
  nextTradingDay : Day
  nextTradingClose : Instant
  lift : Option (Instant × LiftEvidence)

/-- Use the listing market's trading calendar and closing boundary. Event time
is ordered at the consuming engine, so a close event ends this interval. -/
def ShortSalePeriod.valid {Day : Type d} {Instant : Type t} [LinearOrder Day] [Preorder Instant]
    (period : ShortSalePeriod Day Instant) (tradingDay : Day → Prop)
    (isTradingClose : Day → Instant → Prop) : Prop :=
  NextBusinessDay tradingDay period.triggerDay period.nextTradingDay ∧
    isTradingClose period.nextTradingDay period.nextTradingClose ∧
    period.triggerEffectiveAt < period.nextTradingClose ∧
    match period.lift with
    | none => True
    | some (atTime, evidence) =>
        period.triggerEffectiveAt ≤ atTime ∧ atTime < period.nextTradingClose ∧
          earlyLiftAuthorized evidence

def ShortSalePeriod.activeAt {Day : Type d} {Instant : Type t} [Preorder Instant]
    (period : ShortSalePeriod Day Instant) (point : Instant) : Prop :=
  period.triggerEffectiveAt ≤ point ∧ point < period.nextTradingClose ∧
    match period.lift with
    | none => True
    | some (atTime, _) => point < atTime

theorem short_sale_period_ends_at_close {Day : Type d} {Instant : Type t} [Preorder Instant]
    (period : ShortSalePeriod Day Instant) : ¬ period.activeAt period.nextTradingClose :=
  fun active => lt_irrefl _ active.2.1

inductive SaleMark | longSale | shortSale | shortExempt
  deriving DecidableEq

/-- Captures the initial display price and contemporaneous national best bid. -/
structure InitialDisplay where
  price : Rat
  nationalBid : Rat

def grandfathered (initial : Option InitialDisplay) : Prop :=
  ∃ display, initial = some display ∧ display.nationalBid < display.price

structure RestrictionView where
  covered : Prop
  withinOperativeShortSalePeriod : Prop
  nationalBid : Option Rat
  minIncrement : Rat

def RestrictionView.operates (view : RestrictionView) : Prop :=
  view.covered ∧ view.withinOperativeShortSalePeriod

def permittedPrice (bid increment : Rat) : Rat := bid + increment

/-- A restriction on actual executions or displays. No availability of the
national bid is inferred. An inactive test or an exemption carries no price gate. -/
def executionOrDisplayClears (view : RestrictionView) (mark : SaleMark)
    (initial : Option InitialDisplay) (price : Rat) : Prop :=
  view.operates → mark = .shortSale →
    grandfathered initial ∨ ∃ bid, view.nationalBid = some bid ∧ bid < price

theorem short_exempt_clears_the_price_gate (view : RestrictionView)
    (initial : Option InitialDisplay) (price : Rat) :
    executionOrDisplayClears view .shortExempt initial price := by
  intro _ mark
  cases mark

theorem non_grandfathered_short_cannot_execute_at_bid {view : RestrictionView}
    {initial : Option InitialDisplay} {bid : Rat} (operates : view.operates)
    (ref : view.nationalBid = some bid) (ordinary : ¬ grandfathered initial) :
    ¬ executionOrDisplayClears view .shortSale initial bid := by
  intro allowed
  obtain preserved | ⟨nationalBid, found, greater⟩ := allowed operates rfl
  · exact ordinary preserved
  · have same := Option.some.inj (ref.symm.trans found)
    subst nationalBid
    exact lt_irrefl _ greater

inductive SellLimit
  | market
  | atLimit (price : Rat)

def initialRepriceApplies (limit : SellLimit) (bid : Rat) : Prop :=
  match limit with
  | .market => True
  | .atLimit price => price ≤ bid

/-- Further repricing on a decline preserves the original sell limit. -/
def lowestRepricedPrice (limit : SellLimit) (bid increment : Rat) : Rat :=
  match limit with
  | .market => permittedPrice bid increment
  | .atLimit price => max price (permittedPrice bid increment)

theorem short_repricing_respects_original_limit (original bid increment : Rat) :
    original ≤ lowestRepricedPrice (.atLimit original) bid increment :=
  le_max_left _ _

def immediateHandlingApplies (view : RestrictionView) (mark : SaleMark) (ioc iso : Prop) : Prop :=
  view.operates ∧ mark = .shortSale ∧ (ioc ∨ iso)

def immediateExecutionPriceClears (view : RestrictionView) (price : Rat) : Prop :=
  ∃ bid, view.nationalBid = some bid ∧ permittedPrice bid view.minIncrement ≤ price

inductive CrossShortOrder
  | limitOnOpen | marketOnOpen | limitOnClose | marketOnClose

/-- The narrow one-cent spread exception to ordinary cross-order repricing. -/
def convertCrossToMidpoint (view : RestrictionView) (_ : CrossShortOrder) (quote : TwoSidedNBBO Rat)
    (hasRule4703lAdjustedRestingOrder : Prop) (price : Rat) : Prop :=
  view.operates ∧ view.nationalBid = some quote.bestBid ∧
    quote.bestOffer - quote.bestBid = (1 / 100 : Rat) ∧
    ¬ hasRule4703lAdjustedRestingOrder ∧ price = (quote.bestBid + quote.bestOffer) / 2

def remarkRequiresCancellation (view : RestrictionView) (original current : SaleMark)
    (price : Rat) : Prop :=
  view.operates ∧ (original = .longSale ∨ original = .shortExempt) ∧ current = .shortSale ∧
    ∃ bid, view.nationalBid = some bid ∧ price < permittedPrice bid view.minIncrement

def RestrictionView.bindsSelectedBid (view : RestrictionView) (snapshot : SelectedSnapshot) : Prop :=
  snapshot.nationalSide .buy view.nationalBid

end MarketMath.Nasdaq.Equity4.Rule4763
