import MarketMath.Foundations.OpenSystem

namespace MarketMath.OpenSystem

universe s i o

variable {State : Type s} {Input : Type i} {Output : Type o}

/-- Local sequential histories with their input and output labels retained. -/
inductive Executes (system : OpenSystem State Input Output) :
    State → List (Input × Output) → State → Prop
  | nil (state : State) : Executes system state [] state
  | cons {before next after : State} {input : Input} {output : Output}
      {labels : List (Input × Output)} (first : system.step before input output next)
      (rest : Executes system next labels after) :
      Executes system before ((input, output) :: labels) after

/-- Impose a mechanical rule on a candidate relation at the same state and label boundary. -/
def restrict (system : OpenSystem State Input Output)
    (contract : State → Input → Output → State → Prop) : OpenSystem State Input Output where
  step before input output after :=
    system.step before input output after ∧ contract before input output after

theorem restrict_respects (system : OpenSystem State Input Output)
    (contract : State → Input → Output → State → Prop) :
    (system.restrict contract).Respects contract := by
  intro before input output after step
  exact step.2

theorem restrict_preserves_labelled_history (system : OpenSystem State Input Output)
    (contract : State → Input → Output → State → Prop)
    {before after : State} {labels : List (Input × Output)}
    (history : (system.restrict contract).Executes before labels after) :
    system.Executes before labels after := by
  induction history with
  | nil state => exact .nil state
  | cons first _ ih => exact .cons first.1 ih

end MarketMath.OpenSystem
