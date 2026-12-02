import MarketMath.Foundations.OpenSystem

/-! Composition over an arbitrary family of heterogeneous components.
A transition can leave components idle or synchronize them under an explicit
compatibility relation. The index set and the active set need not be finite. -/

namespace MarketMath.OpenSystem

universe n s i o e f

variable {Node : Type n} {State : Node → Type s} {Input : Node → Type i}
variable {Output : Node → Type o} {ExternalInput : Type e} {ExternalOutput : Type f}

abbrev LocalActions (Input : Node → Type i) (Output : Node → Type o) :=
  (node : Node) → Option (Input node × Output node)

def assemble (components : (node : Node) → OpenSystem (State node) (Input node) (Output node))
    (compatible : ExternalInput → ExternalOutput → LocalActions Input Output → Prop) :
    OpenSystem ((node : Node) → State node) ExternalInput ExternalOutput where
  step before input output after :=
    ∃ actions, compatible input output actions ∧ (∃ node, (actions node).isSome = true) ∧
      ∀ node, match actions node with
      | none => before node = after node
      | some (localInput, localOutput) =>
        (components node).step (before node) localInput localOutput (after node)

theorem network_edge_projects
    {components : (node : Node) → OpenSystem (State node) (Input node) (Output node)}
    {compatible : ExternalInput → ExternalOutput → LocalActions Input Output → Prop}
    {before after : (node : Node) → State node}
    (edge : (assemble components compatible).edge before after) (node : Node) :
    (components node).Reaches (before node) (after node) := by
  obtain ⟨_, _, actions, _, _, localSteps⟩ := edge
  have localStep := localSteps node
  cases action : actions node with
  | none =>
    rw [action] at localStep
    rw [show before node = after node from localStep]
    exact .refl
  | some labels =>
    rcases labels with ⟨localInput, localOutput⟩
    rw [action] at localStep
    exact .tail .refl ⟨localInput, localOutput, localStep⟩

theorem network_reach_projects
    {components : (node : Node) → OpenSystem (State node) (Input node) (Output node)}
    {compatible : ExternalInput → ExternalOutput → LocalActions Input Output → Prop}
    {before after : (node : Node) → State node}
    (history : (assemble components compatible).Reaches before after) (node : Node) :
    (components node).Reaches (before node) (after node) := by
  induction history with
  | refl => exact .refl
  | tail _ edge ih => exact ih.trans (network_edge_projects edge node)

end MarketMath.OpenSystem
