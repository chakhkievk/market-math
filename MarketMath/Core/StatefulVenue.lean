import MarketMath.Core.Market

/-! # Venues with internal state

Some venue mechanisms keep state the universal market does not have: the split of an
order into displayed and hidden pieces, refresh requests, timers, and so on. A
*stateful venue* pairs the universal state with an auxiliary component `Aux` and has
two kinds of steps:

* an **external** step is a universal event; the universal component moves by the
  universal relation and the venue relates the auxiliary component before and after;
* an **internal** step changes only the auxiliary component (for example a reserve
  refresh), leaving the universal state unchanged.

Proved here:

* forgetting internal steps maps every stateful-venue history to a universal history
  (`history_projects`), so every universal theorem holds on stateful venues as well;
  in particular supply conservation (`supply_conserved`);
* an invariant of the paired state is established by checking it on each step
  (`invariant_of_steps`).
-/

namespace MarketMath.Core

universe d h a k x y

structure StatefulVenue (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k)
    [AddCommGroup K] (Aux : Type x) (Internal : Type y) where
  rule : State Id Holder Asset K → Aux → Event Id Holder Asset K → State Id Holder Asset K → Aux → Prop
  internal : State Id Holder Asset K → Aux → Internal → Aux → Prop

namespace StatefulVenue

inductive Label (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k) [AddCommGroup K]
    (Internal : Type y)
  | external (event : Event Id Holder Asset K)
  | internal (action : Internal)

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k} {Aux : Type x} {Internal : Type y}
variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K]

def system (venue : StatefulVenue Id Holder Asset K Aux Internal) :
    OpenSystem (State Id Holder Asset K × Aux) (Label Id Holder Asset K Internal) Unit where
  step before label _ after :=
    match label with
    | .external event => before.1.Step event after.1 ∧ venue.rule before.1 before.2 event after.1 after.2
    | .internal action => after.1 = before.1 ∧ venue.internal before.1 before.2 action after.2

omit [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K] in
/-- The universal events of a stateful-venue history. -/
def universalLabels :
    List (Label Id Holder Asset K Internal × Unit) → List (Event Id Holder Asset K × Unit)
  | [] => []
  | (.external event, _) :: rest => (event, ()) :: universalLabels rest
  | (.internal _, _) :: rest => universalLabels rest

theorem history_projects (venue : StatefulVenue Id Holder Asset K Aux Internal)
    {before after : State Id Holder Asset K × Aux}
    {labels : List (Label Id Holder Asset K Internal × Unit)}
    (history : venue.system.Executes before labels after) :
    (universal Id Holder Asset K).Executes before.1 (universalLabels labels) after.1 := by
  induction history with
  | nil state => exact .nil _
  | @cons before next after label output labels first _ ih =>
      cases label with
      | external event => exact .cons first.1 ih
      | internal action =>
          have same : next.1 = before.1 := first.1
          simpa [universalLabels, same] using ih

/-- Universal supply conservation holds on every stateful venue. -/
theorem supply_conserved (venue : StatefulVenue Id Holder Asset K Aux Internal)
    {before after : State Id Holder Asset K × Aux}
    {labels : List (Label Id Holder Asset K Internal × Unit)}
    (history : venue.system.Executes before labels after)
    (noFlows : ∀ label ∈ universalLabels labels, label.1.externalSupply = 0) :
    Positions.supply after.1.ledger = Positions.supply before.1.ledger := by
  rw [State.supply_history (history_projects venue history), List.sum_eq_zero, add_zero]
  intro value mem
  obtain ⟨label, labelMem, rfl⟩ := List.mem_map.mp mem
  exact noFlows label labelMem

omit [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K] in
theorem invariant_of_steps {Input : Type y} {S : Type x} (system : OpenSystem S Input Unit)
    (invariant : S → Prop)
    (preserve : ∀ ⦃before input output after⦄, system.step before input output after →
      invariant before → invariant after)
    {before after : S} {labels : List (Input × Unit)} (history : system.Executes before labels after)
    (initial : invariant before) : invariant after := by
  induction history with
  | nil state => exact initial
  | cons first _ ih => exact ih (preserve first initial)

end StatefulVenue
end MarketMath.Core
