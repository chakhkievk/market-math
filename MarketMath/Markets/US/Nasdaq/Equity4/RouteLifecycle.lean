import MarketMath.Composition.Restriction
import MarketMath.Markets.US.Nasdaq.Equity4.Routing
import MarketMath.Markets.US.Nasdaq.Equity4.BookRelation

/-! Order-lot accounting for an identified outbound route, apart from the
destination's execution and cancellation policy. Each instance covers shares
assigned to one independently accounted lot, from reservation through return.
The time stamp records the return event and its time. -/

namespace MarketMath.Nasdaq.Equity4.Rule4758

universe v t i

inductive LotLocation (Center : Type v) (Time : Type t)
  | ready
  | away (center : Center)
  | returned (center : Center) (atTime : Time)
  | terminal

structure Lot (Center : Type v) (Time : Type t) where
  location : LotLocation Center Time
  remaining : Nat
  executedAway : Nat
  canceled : Nat
  released : Nat

inductive LotDisposition | post | cancel | returnToEnteringParty
  deriving DecidableEq

inductive LotAction (Center : Type v) (Time : Type t)
  | send (center : Center)
  | fill (center : Center) (shares : Nat)
  | requestCancel (center : Center)
  | confirmCancel (center : Center) (shares : Nat)
  | receiveReturn (center : Center) (atTime : Time)
  | disposeNasdaq (disposition : LotDisposition)

def Lot.total {Center : Type v} {Time : Type t} (lot : Lot Center Time) : Nat :=
  lot.remaining + lot.executedAway + lot.canceled + lot.released

def LotDisposition.permitted (strategy : Strategy) : LotDisposition → Prop
  | .post => strategy ≠ .doti ∧ strategy ≠ .directed ∧ strategy ≠ .mopb
  | .cancel => True
  | .returnToEnteringParty => strategy = .directed

def Lot.close {Center : Type v} {Time : Type t} (lot : Lot Center Time) :
    LotDisposition → Lot Center Time
  | .cancel =>
      { lot with
        location := .terminal
        remaining := 0
        canceled := lot.canceled + lot.remaining }
  | .post | .returnToEnteringParty =>
      { lot with
        location := .terminal
        remaining := 0
        released := lot.released + lot.remaining }

def LotRule {Center : Type v} {Time : Type t} (strategy : Strategy)
    (before after : Lot Center Time) : LotAction Center Time → Prop
  | .send center =>
      before.location = .ready ∧ 0 < before.remaining ∧
        after = { before with location := .away center }
  | .fill center shares =>
      before.location = .away center ∧ 0 < shares ∧ shares ≤ before.remaining ∧
        after = {
          before with
          remaining := before.remaining - shares
          executedAway := before.executedAway + shares }
  | .requestCancel center =>
      before.location = .away center ∧ after = before
  | .confirmCancel center shares =>
      before.location = .away center ∧ 0 < shares ∧ shares ≤ before.remaining ∧
        after = {
          before with
          remaining := before.remaining - shares
          canceled := before.canceled + shares }
  | .receiveReturn center atTime =>
      before.location = .away center ∧ 0 < before.remaining ∧
        after = { before with location := .returned center atTime }
  | .disposeNasdaq disposition =>
      (∃ center atTime, before.location = .returned center atTime) ∧
        disposition.permitted strategy ∧ after = before.close disposition

def withLotRules {Center : Type v} {Time : Type t} {Input : Type i} (strategy : Strategy)
    (candidate : OpenSystem (Lot Center Time) Input (LotAction Center Time)) :
    OpenSystem (Lot Center Time) Input (LotAction Center Time) :=
  candidate.restrict fun before _ action after => LotRule strategy before after action

theorem lot_step_conserves_shares {Center : Type v} {Time : Type t}
    {strategy : Strategy} {before after : Lot Center Time} {action : LotAction Center Time}
    (step : LotRule strategy before after action) : after.total = before.total := by
  cases action with
  | send _ | receiveReturn _ _ =>
      obtain ⟨_, _, rfl⟩ := step
      rfl
  | fill _ _ | confirmCancel _ _ =>
      obtain ⟨_, _, bound, rfl⟩ := step
      simp only [Lot.total]
      omega
  | requestCancel _ =>
      rw [step.2]
  | disposeNasdaq disposition =>
      have state : after = before.close disposition := step.2.2
      cases disposition <;> rw [state] <;> simp only [Lot.close, Lot.total] <;> omega

theorem lot_history_conserves_shares {Center : Type v} {Time : Type t} {Input : Type i}
    {strategy : Strategy} {candidate : OpenSystem (Lot Center Time) Input (LotAction Center Time)}
    {before after : Lot Center Time}
    (history : (withLotRules strategy candidate).Reaches before after) :
    after.total = before.total :=
  (withLotRules strategy candidate).invariant_of_reaches (fun lot => lot.total = before.total)
    (by
      intro current input action next step invariant
      exact (lot_step_conserves_shares step.2).trans invariant) history rfl

theorem route_return_stamps_residue {Center : Type v} {Time : Type t}
    {strategy : Strategy} {before after : Lot Center Time} {center : Center} {atTime : Time}
    (step : LotRule strategy before after (.receiveReturn center atTime)) :
    after.location = .returned center atTime ∧ after.remaining = before.remaining := by
  rw [step.2.2]
  exact ⟨rfl, rfl⟩

theorem cancellation_request_leaves_lot_unchanged {Center : Type v} {Time : Type t}
    {strategy : Strategy} {before after : Lot Center Time} {center : Center}
    (step : LotRule strategy before after (.requestCancel center)) : after = before := step.2

theorem doti_return_cannot_post {Center : Type v} {Time : Type t} {before after : Lot Center Time} :
    ¬ LotRule .doti before after (.disposeNasdaq .post) := fun step => step.2.1.1 rfl

/-- Accounting interface when one previously reserved lot exits the route
ledger and posts as a fresh book order. The book order identifier must have no
live shares. A canceled residual leaves this book projection unchanged. -/
def lotDisposalAgreesWithBook {Security : Type*} {OrderId : Security → Type*}
    {Center : Type v} {Time : Type t} {security : Security} (order : OrderId security)
    (lot : Lot Center Time) (disposition : LotDisposition)
    (bookBefore bookAfter : QuantityBook OrderId (fun _ => Nat)) : Prop :=
  if disposition = .post then
    bookBefore security order = 0 ∧ bookAfter security order = lot.remaining ∧
      unchangedOutside bookBefore bookAfter {⟨security, order⟩}
  else bookAfter = bookBefore

def routedLotStep {Security : Type*} {OrderId : Security → Type*}
    {Center : Type v} {Time : Type t} {security : Security} (order : OrderId security)
    (strategy : Strategy) (before after : Lot Center Time)
    (bookBefore bookAfter : QuantityBook OrderId (fun _ => Nat))
    (action : LotAction Center Time) : Prop :=
  LotRule strategy before after action ∧
    match action with
    | .disposeNasdaq disposition =>
        lotDisposalAgreesWithBook order before disposition bookBefore bookAfter
    | _ => bookAfter = bookBefore

theorem posted_lot_matches_executable_residue {Security : Type*} {OrderId : Security → Type*}
    {Center : Type v} {Time : Type t} {security : Security} {order : OrderId security}
    {strategy : Strategy} {before after : Lot Center Time}
    {bookBefore bookAfter : QuantityBook OrderId (fun _ => Nat)}
    (step : routedLotStep order strategy before after bookBefore bookAfter (.disposeNasdaq .post)) :
    bookAfter security order + after.executedAway + after.canceled + before.released =
      before.total := by
  rw [show after = before.close .post from step.1.2.2]
  have posted : bookAfter security order = before.remaining := step.2.2.1
  rw [posted]
  rfl

end MarketMath.Nasdaq.Equity4.Rule4758
