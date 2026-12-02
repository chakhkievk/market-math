import MarketMath.Markets.US.Nasdaq.Equity4.MinimumQuantity
import MarketMath.Markets.US.Nasdaq.Equity4.AuctionClosing
import MarketMath.Markets.US.Nasdaq.Equity4.RouteLifecycle

/-! Align the Rule 4703(e) entry result with actual two-leg book transitions,
and apply the continuing attribute at ordinary matching, auctions and the
MIDP route return. -/

namespace MarketMath.Nasdaq.Equity4.MinimumQuantity

open Rule4757 US.RegNMS

universe s o i
variable {Security : Type s} {OrderId : Security → Type o} {Input : Type i}

abbrev BookQty (OrderId : Security → Type o) := QuantityBook OrderId (fun _ => Nat)
abbrev Core (OrderId : Security → Type o) (Input : Type i) :=
  OpenSystem (BookQty OrderId) Input (BookAction OrderId (fun _ => Nat))

def executionLabels {security : Security} (incoming : OrderId security)
    (fills : List (Input × Allocation (OrderId security))) :
    List (Input × BookAction OrderId (fun _ => Nat)) :=
  fills.map fun (input, fill) => (input, .execute incoming fill.resting fill.shares fill.price none)

theorem minimum_entry_fill_history_debits_incoming {core : Core OrderId Input}
    {security : Security} {incoming : OrderId security}
    {before after : BookQty OrderId} {fills : List (Input × Allocation (OrderId security))}
    (history : (withEquity4BookRules core).Executes before (executionLabels incoming fills) after) :
    Debits (before security incoming) (filledShares (fills.map Prod.snd)) (after security incoming) := by
  induction fills generalizing before with
  | nil =>
      cases history
      simp [filledShares, Debits]
  | cons first later ih =>
      cases history with
      | cons step rest =>
          have firstDebit := (book_execution_debits_both_legs step).1
          have laterDebit := ih rest
          have total := Debits.consecutive firstDebit laterDebit
          simpa [filledShares, Nat.add_comm] using total

structure EntryRun (Order : Type*) (Input : Type*) where
  request : EntryRequest
  minimum : Nat
  queue : List (Contra Order)
  lock : Option RepriceEvidence
  perContraConfigured : Bool
  localLockExists : Prop
  authorizedConstraintSnapshot : Prop
  fillEvents : List (Input × Allocation Order)

def EntryRun.result {Order Input : Type*} (run : EntryRun Order Input) : Attempt Order :=
  plan run.request.mode run.request.side run.request.effectiveTimeInForce run.minimum
    run.request.quantity run.queue run.lock

def EntryRun.lockEvidenceAgrees {Order Input : Type*} (run : EntryRun Order Input) (units : SecurityUnits) : Prop :=
  match run.lock with
  | some evidence =>
      run.localLockExists ∧ evidence.valid run.request.side run.minimum units.priceSchedule ∧
      ∀ item ∈ run.queue, item.executable < run.minimum
  | none =>
      (run.request.mode = .perOrder ∧ run.result.scan.fills = [] ∧
        run.result.disposition = .postHidden) → ¬ run.localLockExists

structure PostEvidence where
  underlyingTypeAllows : Option Rat → Prop
  publishedAsDisplayed : Bool

def settles {security : Security} (incoming : OrderId security) (before after : BookQty OrderId)
    (post : PostEvidence) : Disposition → Prop
  | .completed => after = before ∧ after security incoming = 0
  | .cancel =>
      after security incoming = 0 ∧ unchangedOutside before after {⟨security, incoming⟩}
  | .postHidden =>
      after = before ∧ 0 < before security incoming ∧ post.publishedAsDisplayed = false ∧
        post.underlyingTypeAllows none
  | .repriceHidden price =>
      after = before ∧ 0 < before security incoming ∧ post.publishedAsDisplayed = false ∧
        post.underlyingTypeAllows (some price)
  | .needsDisposition => False

def EntryRun.agreesWithBook {security : Security} (run : EntryRun (OrderId security) Input)
    (incoming : OrderId security) (core : Core OrderId Input) (units : SecurityUnits)
    (post : PostEvidence) (before after : BookQty OrderId) : Prop :=
  run.request.routing = none ∧ run.request.admits run.minimum False ∧
    run.request.mode = modeForMaqSetting run.perContraConfigured ∧
    units.operativeLot = some run.request.lot ∧ run.authorizedConstraintSnapshot ∧
    PriorityQueue (contraSide run.request.side) run.queue ∧ run.lockEvidenceAgrees units ∧
    before security incoming = run.request.quantity ∧
    (∀ item ∈ run.queue, item.executable ≤ before security item.order) ∧
    run.fillEvents.map Prod.snd = run.result.scan.fills ∧
    ∃ afterExecution, (withEquity4BookRules core).Executes before
      (executionLabels incoming run.fillEvents) afterExecution ∧
      settles incoming afterExecution after post run.result.disposition

theorem book_entry_uses_certified_execution_residual {security : Security}
    {run : EntryRun (OrderId security) Input} {incoming : OrderId security}
    {core : Core OrderId Input} {units : SecurityUnits} {post : PostEvidence}
    {before after : BookQty OrderId} (checked : run.agreesWithBook incoming core units post before after) :
    ∃ atSettlement, atSettlement security incoming = run.result.scan.remaining ∧
      (withEquity4BookRules core).Executes before (executionLabels incoming run.fillEvents) atSettlement := by
  obtain ⟨_, _, _, _, _, _, _, initial, _, fills, atSettlement, history, _⟩ := checked
  have debit := minimum_entry_fill_history_debits_incoming history
  rw [initial, fills] at debit
  have planDebit : Debits run.request.quantity (filledShares run.result.scan.fills) run.result.scan.remaining := by
    unfold Debits
    rw [Nat.add_comm]
    exact plan_conserves_initial_quantity ..
  exact ⟨atSettlement, Debits.remaining_unique debit planDebit, history⟩

theorem entry_cancellation_preserves_unrelated_orders {security : Security}
    {incoming : OrderId security} {before after : BookQty OrderId} {post : PostEvidence}
    (canceled : settles incoming before after post .cancel) :
    unchangedOutside before after {⟨security, incoming⟩} := canceled.2

/-- Continue the ordinary minimum once posted using the effective normalized
setting and current residual. An exception is a separately selected rule. -/
def withRestingMinimum (core : Core OrderId Input)
    (minimumAt : BookQty OrderId → Input → (security : Security) → OrderId security → Option Nat) :
    Core OrderId Input :=
  core.restrict fun before input action _ =>
    match action with
    | .execute (security := security) incoming resting amount _ _ =>
        match minimumAt before input security resting with
        | none => True
        | some minimum =>
            let effective := residualMinimum minimum (before security resting)
            restingCanExecute effective (before security incoming) ∧ effective ≤ amount
    | _ => True

theorem posted_minimum_precludes_smaller_incoming_leg {core : Core OrderId Input}
    {minimumAt : BookQty OrderId → Input → (security : Security) → OrderId security → Option Nat}
    {security : Security} {incoming resting : OrderId security} {amount minimum : Nat} {price : Rat}
    {before after : BookQty OrderId} {input : Input} {supplemental : Option (SupplementalMatch Rat Nat)}
    (effective : minimumAt before input security resting = some minimum)
    (below : before security incoming < residualMinimum minimum (before security resting)) :
    ¬ (withRestingMinimum core minimumAt).step before input
      (.execute incoming resting amount price supplemental) after := by
  intro step
  have gate := step.2
  change (match minimumAt before input security resting with
    | none => True
    | some minimum =>
        restingCanExecute (residualMinimum minimum (before security resting)) (before security incoming) ∧
        residualMinimum minimum (before security resting) ≤ amount) at gate
  rw [effective] at gate
  exact (resting_minimum_checks_each_incoming_order below) gate.1

def auctionWithoutMinimum {Order : Type*} (view : Auction.MatchingView Order)
    (minimumAt : Order → Option Nat) : Auction.MatchingView Order :=
  { view with interest := fun order =>
      { view.interest order with eligibleForCross := (view.interest order).eligibleForCross ∧ minimumAt order = none } }

theorem minimum_order_cannot_supply_a_feasible_cross_fill {Order : Type*} [DecidableEq Order]
    {view : Auction.MatchingView Order} {minimumAt : Order → Option Nat} {cross : Auction.Cross}
    {price : Rat} {fills : List (Auction.Fill Order)} {fill : Auction.Fill Order}
    (feasible : (auctionWithoutMinimum view minimumAt).feasible cross price fills)
    (member : fill ∈ fills) :
    minimumAt fill.buyOrder = none ∧ minimumAt fill.sellOrder = none := by
  have checked := feasible.1 fill member
  exact ⟨checked.2.2.2.1.2, checked.2.2.2.2.1.2⟩

namespace MIDP

open Rule4758

/-- At an observed pending decision, the original MIDP threshold is
preserved throughout routing, including the final local recheck. -/
def returnPermits (tif : TimeInForce) (minimum residual : Nat) (localRecheckComplete : Prop) :
    LotDisposition → Prop
  | .post => tif = .marketHoursDay ∧ minimum ≤ residual ∧ localRecheckComplete
  | .cancel => residual < minimum ∨ (tif = .immediateOrCancel ∧ localRecheckComplete)
  | .returnToEnteringParty => False

def withReturnMinimum {Center Time Input : Type*} (tif : TimeInForce) (minimum : Nat)
    (candidate : OpenSystem (Lot Center Time) Input (LotAction Center Time))
    (localRecheckComplete : Lot Center Time → Input → Prop) :
    OpenSystem (Lot Center Time) Input (LotAction Center Time) :=
  (withLotRules .midp candidate).restrict fun before input action _ =>
    match action with
    | .send _ => ¬ midpBelowMinimum before.remaining (some minimum)
    | .disposeNasdaq disposition =>
        returnPermits tif minimum before.remaining (localRecheckComplete before input) disposition
    | _ => True

theorem midp_return_below_original_minimum_cannot_post {tif : TimeInForce} {minimum residual : Nat}
    {checked : Prop} (below : residual < minimum) :
    ¬ returnPermits tif minimum residual checked .post :=
  fun post => Nat.not_le_of_lt below post.2.1

theorem midp_return_cannot_post_without_local_recheck {tif : TimeInForce} {minimum residual : Nat}
    {checked : Prop} (missing : ¬ checked) :
    ¬ returnPermits tif minimum residual checked .post :=
  fun post => missing post.2.2

end MIDP

namespace ETC

open ExtendedClose

structure Interest where
  kind : EligibleClass
  shares : Nat
  minimum : Option Nat
  enteredAt : Rat

def Interest.canMeet (order contra : Interest) : Prop :=
  match order.minimum with
  | none => True
  | some effective => effective ≤ contra.shares

def Interest.wellFormed (order : Interest) : Prop :=
  match order.kind with
  | .etc => True
  | .eligibleLOC => order.minimum = none

def permitsExecution (session : SessionEvidence) (quotes : QuoteEvidence) (time price : Rat)
    (buyer seller : Interest) (shares : Nat) : Prop :=
  executionAllowed session quotes time price buyer.kind seller.kind ∧
    buyer.wellFormed ∧ seller.wellFormed ∧
    0 < shares ∧ shares ≤ buyer.shares ∧ shares ≤ seller.shares ∧
    buyer.canMeet seller ∧ seller.canMeet buyer

/-- The supplied contra snapshot contains the otherwise available ETC orders
at an active ETC observation. Waiting preserves the original ETC entry rank. -/
def waitsWithTimeRank (session : SessionEvidence) (time : Rat) (order : Interest)
    (contra : List Interest) (postedTime : Rat) : Prop :=
  session.activeAt time ∧ order.wellFormed ∧ 0 < order.shares ∧ order.minimum.isSome = true ∧
    (∀ item ∈ contra, ¬ order.canMeet item) ∧ postedTime = order.enteredAt

def imbalanceContribution (order : Interest) : Nat :=
  if order.minimum.isNone then order.shares else 0

theorem etc_does_not_aggregate_small_contra_orders {session : SessionEvidence}
    {quotes : QuoteEvidence} {time price : Rat} {buyer seller : Interest}
    {shares minimum : Nat} (setting : buyer.minimum = some minimum) (below : seller.shares < minimum) :
    ¬ permitsExecution session quotes time price buyer seller shares := by
  intro execution
  obtain ⟨_, _, _, _, _, _, size, _⟩ := execution
  unfold Interest.canMeet at size
  rw [setting] at size
  exact Nat.not_le_of_lt below size

theorem etc_minimum_has_zero_imbalance_contribution {order : Interest} {minimum : Nat}
    (setting : order.minimum = some minimum) : imbalanceContribution order = 0 := by
  simp [imbalanceContribution, setting]

theorem etc_wait_does_not_change_time_rank {session : SessionEvidence} {time postedTime : Rat}
    {order : Interest} {contra : List Interest} (waits : waitsWithTimeRank session time order contra postedTime) :
    postedTime = order.enteredAt := waits.2.2.2.2.2

end ETC
end MarketMath.Nasdaq.Equity4.MinimumQuantity
