import MarketMath.Composition.Restriction
import MarketMath.Markets.US.Nasdaq.Equity4.AntiInternalization
import MarketMath.Markets.US.Nasdaq.Equity4.LimitOrderProtection
import MarketMath.Markets.US.Nasdaq.Equity4.OrdinaryPriority
import MarketMath.Markets.US.Nasdaq.Equity4.SupplementalResidual
import MarketMath.Markets.US.Nasdaq.Equity4.IssuerActions

/-! Typed state and events for the book-quantity projection of Nasdaq Equity 4.
The events describe individual local processing actions. Clearing and communications
use their own state and compatibility relations. -/

namespace MarketMath.Nasdaq.Equity4

open Rule4757

universe u v q i

variable {Security : Type u} {OrderId : Security → Type v} {Quantity : Security → Type q}

/-- Executable remaining quantity, indexed by security and then order identifier.
Zero at this view alone carries no information about the lifecycle of the order. -/
abbrev QuantityBook (OrderId : Security → Type v) (Quantity : Security → Type q) :=
  (security : Security) → OrderId security → Quantity security

inductive BookAction (OrderId : Security → Type v) (Quantity : Security → Type q)
  | checkLimit {security : Security} (order : OrderId security) (entry : LOPEntry)
      (rejectedByLOP : Bool)
  | execute {security : Security} (incoming resting : OrderId security)
      (amount : Quantity security) (price : Rat)
      (supplemental : Option (SupplementalMatch Rat (Quantity security)))
  | disposeSupplemental {security : Security} (order : OrderId security)
      (normalUnit : Quantity security) (disposition : ResidualDisposition)
  | cancelSelfMatch {security : Security} (incoming resting : OrderId security)
      (incomingStrategy : AIQStrategy) (age : OlderOrder)
  | cancelForIssuerAction (affected : Set (Sigma OrderId))

def unchangedOutside (before after : QuantityBook OrderId Quantity)
    (affected : Set (Sigma OrderId)) : Prop :=
  ∀ (security : Security) (order : OrderId security),
    (⟨security, order⟩ : Sigma OrderId) ∉ affected →
      after security order = before security order

variable [∀ security, AddCancelCommMonoid (Quantity security)]
variable [∀ security, LinearOrder (Quantity security)]

/-- Books constrained by the source-backed obligations for supported labels.
The candidate relation supplies matching eligibility, authorized AIQ activation,
correct clock/quote evidence and the sequence of those labels. -/
def bookRule (before : QuantityBook OrderId Quantity)
    (after : QuantityBook OrderId Quantity) : BookAction OrderId Quantity → Prop
  | .checkLimit _ entry rejected => (rejected = true ↔ entry.rejects) ∧ after = before
  | .execute (security := security) incoming resting amount price supplemental =>
      let evidence : Prop := match supplemental with
        | none => True
        | some matchEvidence =>
            matchEvidence.executionPrice = price ∧ supplementalNecessary matchEvidence
      incoming ≠ resting ∧ 0 < amount ∧
        0 ≤ after security incoming ∧ 0 ≤ after security resting ∧
        decrement ⟨before security incoming, amount, after security incoming⟩ ∧
        decrement ⟨before security resting, amount, after security resting⟩ ∧ evidence ∧
        unchangedOutside before after {⟨security, incoming⟩, ⟨security, resting⟩}
  | .disposeSupplemental (security := security) order normalUnit disposition =>
      let next := match disposition with
        | .cancelResidual => 0
        | .complete | .retainResidual => before security order
      SupplementalDisposition (before security order) normalUnit disposition ∧
        after security order = next ∧ unchangedOutside before after {⟨security, order⟩}
  | .cancelSelfMatch (security := security) incoming resting strategy age =>
      incoming ≠ resting ∧ ∃ action, strategy.incomingAction = some action ∧
        cancellationEffect action age ⟨before security incoming, before security resting⟩
          ⟨after security incoming, after security resting⟩ ∧
        unchangedOutside before after {⟨security, incoming⟩, ⟨security, resting⟩}
  | .cancelForIssuerAction affected =>
      (∀ (security : Security) (order : OrderId security),
        (⟨security, order⟩ : Sigma OrderId) ∈ affected → after security order = 0) ∧
      unchangedOutside before after affected

def withEquity4BookRules {Input : Type i}
    (candidate : OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity)) :
    OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity) :=
  candidate.restrict fun before _ action after => bookRule before after action

theorem book_execution_debits_both_legs {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity)}
    {before after : QuantityBook OrderId Quantity} {input : Input}
    {security : Security} {incoming resting : OrderId security}
    {amount : Quantity security} {price : Rat}
    {supplemental : Option (SupplementalMatch Rat (Quantity security))}
    (step : (withEquity4BookRules candidate).step before input
      (.execute incoming resting amount price supplemental) after) :
    Debits (before security incoming) amount (after security incoming) ∧
      Debits (before security resting) amount (after security resting) := by
  obtain ⟨_, _, _, _, incomingDebit, restingDebit, _, _⟩ := step.2
  exact ⟨incomingDebit, restingDebit⟩

theorem incoming_use_remover_cannot_cancel_on_book {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity)}
    {before after : QuantityBook OrderId Quantity} {input : Input}
    {security : Security} {incoming resting : OrderId security} {age : OlderOrder} :
    ¬ (withEquity4BookRules candidate).step before input
      (.cancelSelfMatch incoming resting .useRemover age) after := by
  intro step
  obtain ⟨action, apparentAction, _⟩ := step.2.2
  exact use_remover_cannot_trigger_as_incoming action apparentAction

end MarketMath.Nasdaq.Equity4
