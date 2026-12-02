import MarketMath.Markets.US.Nasdaq.Equity4.ReserveOrders
import MarketMath.Markets.US.Nasdaq.Equity4.ExecutionObservations

/-! Compatibility of the reserve subledger with the same parent order
quantity used by matching and paired OUCH execution observations. -/

namespace MarketMath.Nasdaq.Equity4.Reserve

open US.RegNMS US.MarketData

universe s o i
variable {Security : Type s} {OrderId : Security → Type o}

structure Book (OrderId : Security → Type o) where
  quantity : QuantityBook OrderId (fun _ => Nat)
  reserveAt : QuantityBook OrderId (fun _ => Option State)

def Book.consistent (book : Book OrderId) : Prop :=
  ∀ security order state, book.reserveAt security order = some state →
    book.quantity security order = state.pieces.total

structure ExecutionEvidence (OrderId : Security → Type o) where
  units : Security → SecurityUnits
  /-- The price argument of the operative minimum increment. Boundary
  cases require certified event data instead of a default price argument. -/
  tickBasisForLock : Security → Rat → Option Rat
  termsAt : (security : Security) → OrderId security → Option Terms
  selectedPortion : (security : Security) → OrderId security → Option FilledPortion
  executionEvent : Nat

def ExecutionEvidence.tickAgrees (evidence : ExecutionEvidence OrderId)
    (security : Security) : PostingContext → Prop
  | .racedWithDisplay lockingPrice increment =>
      ∃ basis, evidence.tickBasisForLock security lockingPrice = some basis ∧
        increment = (evidence.units security).priceSchedule.increment basis
  | _ => True

def ExecutionEvidence.agreesWithLeg (evidence : ExecutionEvidence OrderId)
    (before after : Book OrderId) (security : Security) (order : OrderId security) (amount : Nat) : Prop :=
  match evidence.termsAt security order with
  | none => before.reserveAt security order = none ∧ after.reserveAt security order = none
  | some terms =>
      (evidence.units security).operativeLot = some terms.lot ∧
      ∃ old next portion, before.reserveAt security order = some old ∧ after.reserveAt security order = some next ∧
        evidence.selectedPortion security order = some portion ∧
        old.executes next terms.lot evidence.executionEvent amount portion

def ExecutionEvidence.agreesWithAction (evidence : ExecutionEvidence OrderId) (before after : Book OrderId) :
    BookAction OrderId (fun _ => Nat) → Prop
  | .execute (security := security) incoming resting amount _ _ =>
      evidence.agreesWithLeg before after security incoming amount ∧
      evidence.agreesWithLeg before after security resting amount ∧
      unchangedOutside before.reserveAt after.reserveAt {⟨security, incoming⟩, ⟨security, resting⟩}
  | .checkLimit .. => after.reserveAt = before.reserveAt
  | _ => True

structure InitialPosting where
  request : EntryRequest
  side : Rule4757.Side
  presented : Nat
  executed : Nat
  otherwiseRemoved : Nat
  remaining : Nat
  selectedDisplay : Nat
  split : Split
  placement : PostingContext

inductive Action (OrderId : Security → Type o)
  | core (action : BookAction OrderId (fun _ => Nat))
  | initialPosting {security : Security} (order : OrderId security) (entry : InitialPosting)
  | refresh {security : Security} (order : OrderId security) (context : PostingContext) (refresh : Refresh)

def ExecutionEvidence.supports {Input : Type i} (evidence : ExecutionEvidence OrderId)
    (core : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (BookAction OrderId (fun _ => Nat)))
    (before after : Book OrderId) (input : Input) : Action OrderId → Prop
  | .core action => core.step before.quantity input action after.quantity ∧ evidence.agreesWithAction before after action
  | .initialPosting (security := security) order entry =>
      before.reserveAt security order = none ∧ before.quantity security order = 0 ∧
      (evidence.units security).operativeLot = some entry.request.lot ∧
      entryTreatment entry.request.lot entry.request.protocol entry.request.displayedOrder
        entry.request.requestedDisplay = .splitReserve ∧
      evidence.termsAt security order =
        some ⟨entry.request.lot, entry.side, entry.request.requestedDisplay, entry.request.instruction⟩ ∧
      entry.request.posts entry.presented entry.executed entry.otherwiseRemoved entry.remaining
        entry.selectedDisplay entry.split ∧
      evidence.tickAgrees security entry.placement ∧
      0 < entry.split.hidden ∧
      ∃ pieces, pieces.openedWith entry.split ∧ initialPlacementClears pieces entry.side entry.placement ∧
        after.reserveAt security order = some (.opened pieces) ∧
        unchangedOutside before.quantity after.quantity {⟨security, order⟩} ∧
        unchangedOutside before.reserveAt after.reserveAt {⟨security, order⟩}
  | .refresh (security := security) order context refresh =>
      after.quantity = before.quantity ∧
      unchangedOutside before.reserveAt after.reserveAt {⟨security, order⟩} ∧
      evidence.tickAgrees security context ∧
      ∃ terms previous next, evidence.termsAt security order = some terms ∧
        (evidence.units security).operativeLot = some terms.lot ∧
        before.reserveAt security order = some previous ∧ after.reserveAt security order = some next ∧
        previous.refreshes next terms context refresh

def withReserveRules {Input : Type i}
    (candidate : OpenSystem (Book OrderId) Input (Action OrderId))
    (core : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (BookAction OrderId (fun _ => Nat)))
    (observe : Book OrderId → Input → ExecutionEvidence OrderId) :
    OpenSystem (Book OrderId) Input (Action OrderId) :=
  candidate.restrict fun before input action after =>
    before.consistent ∧ after.consistent ∧ (observe before input).supports
      (withEquity4BookRules core) before after input action

theorem book_refresh_preserves_every_parent_quantity {Input : Type i}
    {candidate : OpenSystem (Book OrderId) Input (Action OrderId)}
    {core : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (BookAction OrderId (fun _ => Nat))}
    {observe : Book OrderId → Input → ExecutionEvidence OrderId}
    {before after : Book OrderId} {input : Input} {security : Security} {order : OrderId security}
    {context : PostingContext} {refresh : Refresh}
    (step : (withReserveRules candidate core observe).step before input (.refresh order context refresh) after) :
    after.quantity = before.quantity := step.2.2.2.1

theorem reserve_leg_explains_core_debit {evidence : ExecutionEvidence OrderId}
    {before after : Book OrderId} {security : Security} {order : OrderId security}
    {amount : Nat} {terms : Terms}
    (beforeConsistent : before.consistent) (afterConsistent : after.consistent)
    (agrees : evidence.agreesWithLeg before after security order amount)
    (tracked : evidence.termsAt security order = some terms) :
    Debits (before.quantity security order) amount (after.quantity security order) := by
  unfold ExecutionEvidence.agreesWithLeg at agrees
  rw [tracked] at agrees
  obtain ⟨_, old, next, _, beforeSeen, afterSeen, _, executed⟩ := agrees
  rw [beforeConsistent security order old beforeSeen, afterConsistent security order next afterSeen]
  exact portion_execution_debits_parent executed

/-- Correlate an actual displayed debit, later new display and private
reserve restatement. ITCH sequence numbers and venue event identifiers are
joined by an independently documented relation. -/
def Refresh.agreesWithPublication (refresh : Refresh) (priorReference : Nat) (symbol : Wire.Bytes)
    (correlatesCause : Nat → Nat → Prop) (executed added : Located ITCH.OrderMessage)
    (restated : OUCH.Message) : Prop :=
  executed.sequence < added.sequence ∧ correlatesCause executed.sequence refresh.causedBy ∧
    executed.value.header.locate = added.value.header.locate ∧
    match executed.value.event, added.value.event, restated.event with
    | .execute execution, .add addition, .restated reason reference shares price =>
        execution.reference = priorReference ∧ addition.reference = refresh.reference ∧ addition.symbol = symbol ∧
        addition.shares = refresh.placed.shown ∧ addition.price = refresh.placed.displayPrice ∧
        reason = Wire.ascii 'R' ∧ reference = some refresh.reference ∧
        shares = some refresh.placed.shown ∧ price = some refresh.placed.displayPrice
    | _, _, _ => False

theorem valid_refresh_publication_follows_display_execution {refresh : Refresh}
    {priorReference : Nat} {symbol : Wire.Bytes} {correlatesCause : Nat → Nat → Prop}
    {executed added : Located ITCH.OrderMessage} {restated : OUCH.Message}
    (agrees : refresh.agreesWithPublication priorReference symbol correlatesCause executed added restated) :
    executed.sequence < added.sequence := agrees.1

end MarketMath.Nasdaq.Equity4.Reserve
