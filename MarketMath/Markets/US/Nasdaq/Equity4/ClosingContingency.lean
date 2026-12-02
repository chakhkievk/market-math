import MarketMath.Markets.US.Nasdaq.Equity4.AuctionMatching

/-! Equity 4 Rule 4754(b)(8). The normalized input is a single security's
consolidated tape, in processor order. A set of receipt-time-stamped updates
resolves original trades, corrections and breaks at the calculation cutoff. -/

namespace MarketMath.Nasdaq.Equity4.ClosingContingency

structure ConsolidatedSale where
  executionAt : Rat
  sequence : Nat
  shares : Nat
  price : Rat
  lastSaleEligible : Bool

structure TapeUpdate (TradeId : Type*) where
  id : TradeId
  processedAt : Rat
  /-- The full replacement record, or no record following a trade break. -/
  reportedSale : Option ConsolidatedSale

variable {TradeId : Type*} [DecidableEq TradeId]

def TapeUpdate.applyAsOf (cutoff : Rat) (visible : List (TradeId × ConsolidatedSale))
    (update : TapeUpdate TradeId) : List (TradeId × ConsolidatedSale) :=
  if update.processedAt ≤ cutoff then
    let remaining := visible.filter fun (id, _) => decide (id ≠ update.id)
    match update.reportedSale with
    | none => remaining
    | some sale => (update.id, sale) :: remaining
  else visible

def tapeAsOf (updates : List (TapeUpdate TradeId)) (cutoff : Rat) : List ConsolidatedSale :=
  (updates.foldl (TapeUpdate.applyAsOf cutoff) []).map Prod.snd

theorem tape_update_after_cutoff_has_no_effect {update : TapeUpdate TradeId}
    {cutoff : Rat} {visible : List (TradeId × ConsolidatedSale)}
    (later : cutoff < update.processedAt) :
    update.applyAsOf cutoff visible = visible := by
  simp [TapeUpdate.applyAsOf, not_le_of_gt later]

structure RegularSession where
  opensAt : Rat
  closesAt : Rat

def ConsolidatedSale.eligibleDuring (sale : ConsolidatedSale) (session : RegularSession) : Prop :=
  sale.lastSaleEligible = true ∧ 0 < sale.shares ∧
    session.opensAt ≤ sale.executionAt ∧ sale.executionAt ≤ session.closesAt

instance (sale : ConsolidatedSale) (session : RegularSession) :
    Decidable (sale.eligibleDuring session) := by
  unfold ConsolidatedSale.eligibleDuring
  infer_instance

def eligibleRegularSales (session : RegularSession) (sales : List ConsolidatedSale) :
    List ConsolidatedSale :=
  sales.filter fun sale => decide (sale.eligibleDuring session)

def finalFiveMinuteSales (session : RegularSession) (sales : List ConsolidatedSale) :
    List ConsolidatedSale :=
  (eligibleRegularSales session sales).filter fun sale =>
    decide (session.closesAt - 300 ≤ sale.executionAt)

def saleVolume (sales : List ConsolidatedSale) : Nat :=
  sales.foldr (fun sale total => sale.shares + total) 0

def saleVWAP (sales : List ConsolidatedSale) : Option Rat :=
  let volume := saleVolume sales
  if volume = 0 then none else
    some (sales.foldr (fun sale total => sale.price * (sale.shares : Rat) + total) 0 / (volume : Rat))

def latestByConsolidatedSequence (sales : List ConsolidatedSale) : Option ConsolidatedSale :=
  sales.foldl (fun best next =>
    match best with
    | none => some next
    | some previous => if previous.sequence < next.sequence then some next else best) none

inductive PriceReading | unobserved | absent | observed (price : Rat)

inductive Source
  | alternateExchange (price : Rat)
  | consolidatedVWAP (price : Rat)
  | consolidatedLastSale (price : Rat)
  | priorNasdaqClose (price : Rat)
  | noPublication
  deriving DecidableEq

inductive AuthorizedDecisionMaker | president | designatedSeniorExecutive

structure Decision where
  atTime : Rat
  decisionMaker : AuthorizedDecisionMaker
  disruptionPreventsClosingCross : Prop
  standardProcedureDeterminedUnavailable : Prop
  alternateExchangeDesignated : Prop
  noticesAsSoonAsPossibleOnAllNamedChannels : Prop

def Decision.valid (decision : Decision) : Prop :=
  decision.disruptionPreventsClosingCross ∧ decision.standardProcedureDeterminedUnavailable ∧
    (decision.atTime ≤ 54000 → decision.alternateExchangeDesignated) ∧
    decision.noticesAsSoonAsPossibleOnAllNamedChannels

structure PriceInputs (TradeId : Type*) where
  session : RegularSession
  updates : List (TapeUpdate TradeId)
  calculatedAt : Rat
  completeNormalizedTapeThroughCalculation : Prop
  alternateExchangeClose : PriceReading
  priorNOCP : PriceReading

def PriceInputs.consolidatedFallback (data : PriceInputs TradeId) : Option Source :=
  let trades := tapeAsOf data.updates data.calculatedAt
  match saleVWAP (finalFiveMinuteSales data.session trades) with
  | some price => some (.consolidatedVWAP price)
  | none =>
    match latestByConsolidatedSequence (eligibleRegularSales data.session trades) with
    | some lastSale => some (.consolidatedLastSale lastSale.price)
    | none =>
      match data.priorNOCP with
      | .observed price => some (.priorNasdaqClose price)
      | .absent => some .noPublication
      | .unobserved => none

def PriceInputs.priceSource (data : PriceInputs TradeId) (decisionAt : Rat) : Option Source :=
  if decisionAt ≤ 54000 then
    match data.alternateExchangeClose with
    | .observed price => some (.alternateExchange price)
    | .absent => data.consolidatedFallback
    | .unobserved => none
  else data.consolidatedFallback

def PriceInputs.reportableSource (data : PriceInputs TradeId) (decision : Decision)
    (source : Source) : Prop :=
  decision.valid ∧ data.session.opensAt ≤ data.session.closesAt ∧
    data.session.closesAt ≤ data.calculatedAt ∧ decision.atTime ≤ data.calculatedAt ∧
    (match source with
    | .alternateExchange _ => True
    | _ => data.completeNormalizedTapeThroughCalculation) ∧
    data.priceSource decision.atTime = some source

theorem contingency_at_1500_uses_observed_alternate_close {data : PriceInputs TradeId}
    {price : Rat} (observed : data.alternateExchangeClose = .observed price) :
    data.priceSource 54000 = some (.alternateExchange price) := by
  simp [PriceInputs.priceSource, observed]

theorem contingency_after_1500_uses_consolidated_fallback {data : PriceInputs TradeId} {time : Rat}
    (later : 54000 < time) : data.priceSource time = data.consolidatedFallback := by
  simp [PriceInputs.priceSource, not_le_of_gt later]

theorem unknown_alternate_exchange_close_blocks_early_fallback {data : PriceInputs TradeId}
    {time : Rat} (early : time ≤ 54000) (missing : data.alternateExchangeClose = .unobserved) :
    data.priceSource time = none := by
  simp [PriceInputs.priceSource, early, missing]

universe s v
variable {Security : Type s} {OrderId : Security → Type v}

structure Cancellation (Order : Type*) where
  decision : Decision
  designatedCloseInterestResidingInNasdaq : Order → Prop

def Cancellation.bookStep (security : Security) (action : Cancellation (OrderId security))
    (before after : QuantityBook OrderId (fun _ => Nat)) : Prop :=
  action.decision.valid ∧
    (∀ order, action.designatedCloseInterestResidingInNasdaq order → after security order = 0) ∧
    (∀ order, ¬ action.designatedCloseInterestResidingInNasdaq order →
      after security order = before security order) ∧
    unchangedOutside before after {key : Sigma OrderId | key.1 = security}

def afterHoursStart (decision : Decision) (disruptionResolvedAt : Option Rat) (time : Rat) : Prop :=
  decision.valid ∧ (time = 57600 ∨ disruptionResolvedAt = some time)

end MarketMath.Nasdaq.Equity4.ClosingContingency
