import MarketMath.Markets.US.MarketData.OuchExecutions

/-! Compatibility between Equity 4 Rule 4757(a)(2), public display
observations and both private execution reports. Displayed and total
remaining quantities are different coordinates of the market state. -/

namespace MarketMath.Nasdaq.Equity4

open US.MarketData

universe s v a d i
variable {Security : Type s} {OrderId : Security → Type v} {Account : Type a} {Day : Type d}

structure PrivateExecutionPair (Day : Type d) (Account : Type a) where
  incomingCapture : OUCH.AccountCapture Day Account
  restingCapture : OUCH.AccountCapture Day Account
  incomingFill : OUCH.ObservedExecution
  restingFill : OUCH.ObservedExecution
  sameVenueAndSession : Prop
  receiptEventsCorrelatedWithExecution : Prop

def PrivateExecutionPair.confirms (pair : PrivateExecutionPair Day Account) (sessionDate : Day)
    (incoming resting : Account × OUCH.RequestKey) (quantity : Nat) (price : Rat) : Prop :=
  pair.sameVenueAndSession ∧ pair.receiptEventsCorrelatedWithExecution ∧
    pair.incomingCapture.date = sessionDate ∧ pair.restingCapture.date = sessionDate ∧
    (pair.incomingCapture.account, pair.incomingFill.user) = incoming ∧
    (pair.restingCapture.account, pair.restingFill.user) = resting ∧ incoming ≠ resting ∧
    pair.incomingCapture.documentsExecution pair.incomingFill ∧
    pair.restingCapture.documentsExecution pair.restingFill ∧
    pair.incomingFill.fill.matchNumber = pair.restingFill.fill.matchNumber ∧
    pair.incomingFill.fill.shares = quantity ∧ pair.restingFill.fill.shares = quantity ∧
    pair.incomingFill.fill.price = price ∧ pair.restingFill.fill.price = price

def PrivateExecutionPair.confirmsAction (pair : PrivateExecutionPair Day Account) (sessionDate : Day)
    (privateId : (security : Security) → OrderId security → Account × OUCH.RequestKey) :
    BookAction OrderId (fun _ => Nat) → Prop
  | .execute (security := security) incoming resting quantity price _ =>
      pair.confirms sessionDate (privateId security incoming) (privateId security resting) quantity price
  | _ => True

def withPairedExecutionObservations {Input : Type i}
    (core : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (BookAction OrderId (fun _ => Nat)))
    (observe : QuantityBook OrderId (fun _ => Nat) → Input → PrivateExecutionPair Day Account)
    (day : Input → Day) (expectsPairedOUCH : Input → BookAction OrderId (fun _ => Nat) → Prop)
    (privateId : Input → (security : Security) → OrderId security → Account × OUCH.RequestKey) :
    OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (BookAction OrderId (fun _ => Nat)) :=
  (withEquity4BookRules core).restrict fun before input action _ =>
    expectsPairedOUCH input action → (observe before input).confirmsAction (day input) (privateId input) action

theorem paired_execution_confirms_both_book_debits {Input : Type i}
    {core : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (BookAction OrderId (fun _ => Nat))}
    {observe : QuantityBook OrderId (fun _ => Nat) → Input → PrivateExecutionPair Day Account}
    {day : Input → Day} {expects : Input → BookAction OrderId (fun _ => Nat) → Prop}
    {privateId : Input → (security : Security) → OrderId security → Account × OUCH.RequestKey}
    {input : Input} {before after : QuantityBook OrderId (fun _ => Nat)}
    {security : Security} {incoming resting : OrderId security} {quantity : Nat} {price : Rat}
    {supplemental : Option (Rule4757.SupplementalMatch Rat Nat)}
    (step : (withPairedExecutionObservations core observe day expects privateId).step before input
      (.execute incoming resting quantity price supplemental) after)
    (applicable : expects input (.execute incoming resting quantity price supplemental)) :
    let pair := observe before input
    pair.incomingFill.fill.matchNumber = pair.restingFill.fill.matchNumber ∧
      Debits (before security incoming) pair.incomingFill.fill.shares (after security incoming) ∧
      Debits (before security resting) pair.restingFill.fill.shares (after security resting) := by
  have localRule := book_execution_debits_both_legs step.1
  have agreed : (observe before input).confirms (day input)
      (privateId input security incoming) (privateId input security resting) quantity price := step.2 applicable
  obtain ⟨_, _, _, _, _, _, _, _, _, matchAgrees, incomingAgrees, restingAgrees, _, _⟩ := agreed
  exact ⟨matchAgrees, incomingAgrees.symm ▸ localRule.1, restingAgrees.symm ▸ localRule.2⟩

def publicFillMatchesPrivate (displayed : ITCH.DisplayedFill) (execution : OUCH.ObservedExecution)
    (sameReferenceScopeAndEvent : OUCH.RequestKey → Nat → Prop) : Prop :=
  sameReferenceScopeAndEvent execution.user displayed.reference ∧
    displayed.matchNumber = execution.fill.matchNumber ∧ displayed.amount = execution.fill.shares ∧
    displayed.executionPrice = execution.fill.price

theorem reported_public_residual_agrees_when_full_order_was_displayed
    {displayed : ITCH.DisplayedFill} {execution : OUCH.ObservedExecution}
    {sameReference : OUCH.RequestKey → Nat → Prop} {before after : Nat}
    (agrees : publicFillMatchesPrivate displayed execution sameReference)
    (displayedDebit : Debits displayed.priorDisplayed displayed.amount displayed.remainingDisplayed)
    (bookDebit : Debits before execution.fill.shares after)
    (fullyDisplayed : displayed.priorDisplayed = before) :
    displayed.remainingDisplayed = after := by
  have common : Debits before execution.fill.shares displayed.remainingDisplayed := by
    simpa [fullyDisplayed, agrees.2.2.1] using displayedDebit
  exact Debits.remaining_unique common bookDebit

end MarketMath.Nasdaq.Equity4
