import Mathlib.Data.Set.Basic

namespace MarketMath
universe a p o

/-- Observations may be private and depend on the participant and the world-point.
Choose a world-point carrying history whenever observations have memory. -/
abbrev Observation (Agent : Type a) (Point : Type p) (Signal : Agent → Type o) :=
  (agent : Agent) → Point → Set (Signal agent)

namespace Observation

variable {Agent : Type a} {Point : Type p} {Signal : Agent → Type o}

def possible (view : Observation Agent Point Signal) (agent : Agent)
    (signal : Signal agent) : Set Point :=
  {point | signal ∈ view agent point}

def Certain (view : Observation Agent Point Signal) (agent : Agent)
    (signal : Signal agent) (claim : Set Point) : Prop :=
  (view.possible agent signal).Nonempty ∧ view.possible agent signal ⊆ claim

theorem certain_of_received (view : Observation Agent Point Signal) (agent : Agent)
    {signal : Signal agent} {claim : Set Point} {actual : Point}
    (received : signal ∈ view agent actual) (known : view.Certain agent signal claim) :
    actual ∈ claim :=
  known.2 received

theorem not_certain_of_counterexample (view : Observation Agent Point Signal)
    (agent : Agent) {signal : Signal agent} {claim : Set Point} {alternative : Point}
    (possibleAlternative : signal ∈ view agent alternative) (different : alternative ∉ claim) :
    ¬ view.Certain agent signal claim :=
  fun known => different (known.2 possibleAlternative)

end Observation
end MarketMath
