import MarketMath.Markets.US.Nasdaq.Equity4.VolatilityOrders
import MarketMath.Markets.US.Nasdaq.Equity4.AuctionLifecycle
import MarketMath.Markets.US.Nasdaq.Equity4.RouteLifecycle

/-! Rule 4120(b)(1)(C)(ii)(d)–(e) on the shared unit-sensitive and auction
book. It also constrains the send step of the existing route-lot ledger. -/

namespace MarketMath.Nasdaq.Equity4.Rule4120

open US.RegNMS US.Regulation.LULD Rule4763

inductive BandReading
  | inapplicable
  | missingApplicableBands
  | effective (bands : Bands)

def BandReading.clearsDisplay (reading : BandReading) (side : QuoteSide) (price : Rat) : Prop :=
  match reading with
  | .inapplicable => True
  | .missingApplicableBands => False
  | .effective bands => bands.ordered ∧ ¬ bands.aggressiveOutside side price

def BandReading.clearsExecution (reading : BandReading) (exclusion : TradeExclusionEvidence)
    (price : Rat) : Prop :=
  match reading with
  | .inapplicable => True
  | .missingApplicableBands => exclusion.exempt
  | .effective bands => bands.ordered ∧ (bands.contains price ∨ exclusion.exempt)

def BandReading.clearsSend (reading : BandReading) (route : RouteCheck) : Prop :=
  match reading with
  | .inapplicable => True
  | .missingApplicableBands => False
  | .effective bands => route.clears bands

def auctionSession : Auction.Cross → SinglePriceSession
  | .opening => .opening
  | .halt => .reopening
  | .closing | .luldClosing | .hybridClosing => .closing

universe s o i
variable {Security : Type s} {OrderId : Security → Type o}

structure MarketEvidence (OrderId : Security → Type o) where
  bands : Security → BandReading
  tradingPauseInForce : Security → Prop
  nasdaqIsPrimaryListingExchange : Security → Prop
  lastSaleEffect : Security → Rat → LastSaleEffect
  rule611ExceptedOrExempt : Security → Rat → Prop
  closeOrHaltOrderScope : (security : Security) → OrderId security → AuctionOrderScope
  pricedInterestObserved : (security : Security) → OrderId security → QuoteSide → Rat → Prop
  residentTermsObserved : (security : Security) → OrderId security → ResidentLimit → Prop
  /-- True iff the attempted quantity is the residual of the named attempt
  and could not execute within the effective bands. -/
  bandLimitedAttempt : (security : Security) → OrderId security → RemainderClass → QuoteSide →
    Nat → Prop

def MarketEvidence.executionClears (evidence : MarketEvidence OrderId) (security : Security)
    (auction : Option SinglePriceSession) (price : Rat) : Prop :=
  ¬ evidence.tradingPauseInForce security ∧
    (evidence.bands security).clearsExecution
      ⟨auction, evidence.nasdaqIsPrimaryListingExchange security, evidence.lastSaleEffect security price,
        evidence.rule611ExceptedOrExempt security price⟩ price

def MarketEvidence.agreesWithCore (evidence : MarketEvidence OrderId) :
    Auction.Action OrderId → Prop
  | .book (.book (.execute (security := security) _ _ _ price _)) =>
      evidence.executionClears security none price
  | .book (.publishQuote security aggregate report) =>
      (evidence.bands security).clearsDisplay (quoteSide aggregate.quotingSide) report.price
  | .cross (security := security) run =>
      0 < Auction.pairedShares run.fills →
        evidence.executionClears security (some (auctionSession run.context.kind)) run.selectedPrice
  | .specialClose (security := security) run =>
      evidence.executionClears security (some .closing) run.selectedPrice
  | _ => True

structure RestingRank where
  price : Rat
  stamp : Nat
  deriving DecidableEq

structure BookState (OrderId : Security → Type o) where
  quantity : QuantityBook OrderId (fun _ => Nat)
  restingRank : QuantityBook OrderId (fun _ => Option RestingRank)

/-- Local event stamps are venue priority labels. They are separate from ET
and are supplied by the selected processing sequence. -/
def observedRankChange (old next : Option RestingRank) (eventStamp : Nat)
    (treatment : OrderTreatment) : Prop :=
  match treatment with
  | .retain => next = old
  | .cancel => next = none
  | .reprice price =>
      (∀ existing, old = some existing → existing.stamp < eventStamp) ∧
        next = some ⟨price, eventStamp⟩

def OrderTreatment.quantityAfter (before : Nat) : OrderTreatment → Nat
  | .retain | .reprice _ => before
  | .cancel => 0

def BookState.adjustsOrder (before after : BookState OrderId) (security : Security)
    (order : OrderId security) (eventStamp : Nat) (treatment : OrderTreatment) : Prop :=
  observedRankChange (before.restingRank security order) (after.restingRank security order) eventStamp treatment ∧
    after.quantity security order = treatment.quantityAfter (before.quantity security order) ∧
    unchangedOutside before.quantity after.quantity {⟨security, order⟩} ∧
    unchangedOutside before.restingRank after.restingRank {⟨security, order⟩}

inductive Action (OrderId : Security → Type o)
  | core (action : Auction.Action OrderId)
  | incomingLimit {security : Security} (order : OrderId security) (side : QuoteSide)
      (incomingPrice : Rat) (eventStamp : Nat) (treatment : OrderTreatment)
  | restingBandMove {security : Security} (order : OrderId security) (terms : ResidentLimit)
      (eventStamp : Nat) (treatment : OrderTreatment)
  | unfilledRemainder {security : Security} (order : OrderId security) (side : QuoteSide)
      (kind : RemainderClass) (eventStamp : Nat) (treatment : RemainderTreatment)
  | shortBandReprice {security : Security} (order : OrderId security) (incomingPrice price : Rat)
      (eventStamp : Nat)

def MarketEvidence.agreesWithBookEvent {Input : Type i} (evidence : MarketEvidence OrderId)
    (unitEvidence : UnitSensitiveEvidence OrderId)
    (core : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Auction.Action OrderId))
    (before after : BookState OrderId) (input : Input) : Action OrderId → Prop
  | .core action => core.step before.quantity input action after.quantity ∧ evidence.agreesWithCore action
  | .incomingLimit (security := security) order side price stamp treatment =>
      ∃ bands, evidence.bands security = .effective bands ∧ bands.ordered ∧
        evidence.pricedInterestObserved security order side price ∧
        (evidence.closeOrHaltOrderScope security order).allowsBandTreatment treatment ∧
        (match evidence.closeOrHaltOrderScope security order with
        | .onClose | .haltAuction => True
        | .other =>
            treatment = if bands.aggressiveOutside side price
              then .reprice (limitAtBand bands side price) else .retain) ∧
        before.adjustsOrder after security order stamp treatment
  | .restingBandMove (security := security) order terms stamp treatment =>
      ∃ bands, evidence.bands security = .effective bands ∧
        evidence.residentTermsObserved security order terms ∧
        (evidence.closeOrHaltOrderScope security order).allowsBandTreatment treatment ∧
        (∃ existing, before.restingRank security order = some existing ∧ existing.price = terms.residentPrice) ∧
        0 < before.quantity security order ∧ terms.handlesBandMove bands treatment ∧
        before.adjustsOrder after security order stamp treatment
  | .unfilledRemainder (security := security) order side kind stamp treatment =>
      ∃ bands, evidence.bands security = .effective bands ∧ bands.ordered ∧
        evidence.closeOrHaltOrderScope security order = .other ∧
        0 < before.quantity security order ∧
        evidence.bandLimitedAttempt security order kind side (before.quantity security order) ∧
        treatment = remainderTreatment bands side kind ∧
        before.adjustsOrder after security order stamp
          (match treatment with | .cancel => .cancel | .post price => .reprice price)
  | .shortBandReprice (security := security) order incomingPrice price stamp =>
      ∃ bands, evidence.bands security = .effective bands ∧
        evidence.closeOrHaltOrderScope security order = .other ∧
        evidence.pricedInterestObserved security order .offer incomingPrice ∧
        shortRepricing bands (unitEvidence.units security) (unitEvidence.book.shortSaleRestriction security)
          (unitEvidence.book.quotations security) (unitEvidence.book.saleMark security order) incomingPrice price ∧
        before.adjustsOrder after security order stamp (.reprice price)

def withVolatilityBookRules {Input : Type i} [∀ security, DecidableEq (OrderId security)]
    (candidate : OpenSystem (BookState OrderId) Input (Action OrderId))
    (auctionCandidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Auction.Action OrderId))
    (bookCandidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId))
    (observeUnits : QuantityBook OrderId (fun _ => Nat) → Input → UnitSensitiveEvidence OrderId)
    (observe : BookState OrderId → Input → MarketEvidence OrderId) :
    OpenSystem (BookState OrderId) Input (Action OrderId) :=
  let core := Auction.withCrossRules auctionCandidate (withUnitSensitiveRules bookCandidate observeUnits)
  candidate.restrict fun before input action after =>
    (observe before input).agreesWithBookEvent (observeUnits before.quantity input) core before after input action

theorem band_reprice_renews_rank_without_altering_quantity
    {before after : BookState OrderId} {security : Security} {order : OrderId security}
    {price : Rat} {old : RestingRank} {stamp : Nat}
    (adjusted : before.adjustsOrder after security order stamp (.reprice price))
    (rank : before.restingRank security order = some old) :
    old.stamp < stamp ∧ after.restingRank security order = some ⟨price, stamp⟩ ∧
      after.quantity security order = before.quantity security order := by
  exact ⟨adjusted.1.1 old rank, adjusted.1.2, adjusted.2.1⟩

theorem band_limited_ioc_remainder_is_canceled {Input : Type i}
    {evidence : MarketEvidence OrderId}
    {unitEvidence : UnitSensitiveEvidence OrderId}
    {core : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Auction.Action OrderId)}
    {before after : BookState OrderId} {input : Input} {security : Security}
    {order : OrderId security} {side : QuoteSide} {stamp : Nat} {treatment : RemainderTreatment}
    (step : evidence.agreesWithBookEvent unitEvidence core before after input
      (.unfilledRemainder order side .immediateOrCancel stamp treatment)) :
    treatment = .cancel ∧ after.quantity security order = 0 ∧ after.restingRank security order = none := by
  obtain ⟨_, _, _, _, _, _, rfl, effect⟩ := step
  exact ⟨rfl, effect.2.1, effect.1⟩

theorem core_continuous_execution_respects_pause {evidence : MarketEvidence OrderId}
    {security : Security} {incoming resting : OrderId security} {shares : Nat} {price : Rat}
    (allowed : evidence.agreesWithCore (.book (.book (.execute incoming resting shares price none)))) :
    ¬ evidence.tradingPauseInForce security := allowed.1

theorem ordinary_core_trade_is_in_published_bands {evidence : MarketEvidence OrderId}
    {security : Security} {incoming resting : OrderId security} {shares : Nat} {price : Rat}
    {bands : Bands}
    (allowed : evidence.agreesWithCore (.book (.book (.execute incoming resting shares price none))))
    (observed : evidence.bands security = .effective bands)
    (reportUpdatesLastSale : evidence.lastSaleEffect security price = .updates) :
    bands.contains price := by
  have limit := allowed.2
  rw [observed] at limit
  apply limit.2.resolve_right
  rintro (⟨auction, _⟩ | ⟨different, _⟩)
  · cases auction
  · rw [reportUpdatesLastSale] at different
    cases different

theorem primary_special_cross_may_clear_outside_continuous_bands {evidence : MarketEvidence OrderId}
    {security : Security} {run : Auction.SpecialCloseRun (OrderId security)} {bands : Bands}
    (noPause : ¬ evidence.tradingPauseInForce security)
    (primary : evidence.nasdaqIsPrimaryListingExchange security)
    (observed : evidence.bands security = .effective bands) (ordered : bands.ordered) :
    evidence.agreesWithCore (.specialClose run) := by
  refine ⟨noPause, ?_⟩
  rw [observed]
  exact ⟨ordered, Or.inr (Or.inl ⟨rfl, primary⟩)⟩

def routedLotStepWithBands {Center Time : Type*} {security : Security} (order : OrderId security)
    (strategy : Rule4758.Strategy) (before after : Rule4758.Lot Center Time)
    (bookBefore bookAfter : QuantityBook OrderId (fun _ => Nat))
    (reading : BandReading) (observeRoute : Center → RouteCheck) (action : Rule4758.LotAction Center Time) : Prop :=
  Rule4758.routedLotStep order strategy before after bookBefore bookAfter action ∧
    match action with
    | .send center =>
        let route := observeRoute center
        route.instruction.baseStrategy = strategy ∧ route.instruction.allowsDestination route.destination ∧
          reading.clearsSend route
    | _ => True

theorem send_reserved_lot_rejects_outside_normal_away_quote {Center Time : Type*}
    {security : Security} {order : OrderId security} {strategy : Rule4758.Strategy}
    {before after : Rule4758.Lot Center Time}
    {bookBefore bookAfter : QuantityBook OrderId (fun _ => Nat)}
    {bands : Bands} {observeRoute : Center → RouteCheck} {center : Center} {price : Rat}
    (step : routedLotStepWithBands order strategy before after bookBefore bookAfter
      (.effective bands) observeRoute (.send center))
    (ordinary : ¬ (observeRoute center).instruction.quoteGuardException)
    (quote : (observeRoute center).awayContra = .observed price) :
    ¬ bands.aggressiveOutside (observeRoute center).side price := by
  exact ordinary_route_cannot_face_aggressively_outside_contra step.2.2.2 ordinary quote

theorem dotz_send_keeps_doti_family_and_excludes_texas {Center Time : Type*}
    {security : Security} {order : OrderId security} {strategy : Rule4758.Strategy}
    {before after : Rule4758.Lot Center Time}
    {bookBefore bookAfter : QuantityBook OrderId (fun _ => Nat)}
    {reading : BandReading} {observeRoute : Center → RouteCheck} {center : Center}
    (step : routedLotStepWithBands order strategy before after bookBefore bookAfter
      reading observeRoute (.send center))
    (dotz : (observeRoute center).instruction = .dotz) :
    strategy = .doti ∧ (observeRoute center).destination ≠ .nasdaqTexasEquities := by
  have strategyUsed := step.2.1
  rw [dotz] at strategyUsed
  exact ⟨strategyUsed.symm, step.2.2.1 dotz⟩

end MarketMath.Nasdaq.Equity4.Rule4120
