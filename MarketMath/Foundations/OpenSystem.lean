import Mathlib.Logic.Relation

/-! A labelled transition relation describes local steps of an open component. -/

namespace MarketMath

universe s i o

structure OpenSystem (State : Type s) (Input : Type i) (Output : Type o) where
  step : State → Input → Output → State → Prop

namespace OpenSystem

variable {State : Type s} {Input : Type i} {Output : Type o}

/-- Hides one step's labels. Reachability theorems below use only the endpoints. -/
def edge (M : OpenSystem State Input Output) (before after : State) : Prop :=
  ∃ input output, M.step before input output after

def Reaches (M : OpenSystem State Input Output) : State → State → Prop :=
  Relation.ReflTransGen M.edge

def Enabled (M : OpenSystem State Input Output) (before : State) (input : Input) : Prop :=
  ∃ output after, M.step before input output after

def Respects (M : OpenSystem State Input Output)
    (contract : State → Input → Output → State → Prop) : Prop :=
  ∀ ⦃before input output after⦄, M.step before input output after →
    contract before input output after

theorem invariant_of_reaches (M : OpenSystem State Input Output) (P : State → Prop)
    (preserve : M.Respects fun before _ _ after => P before → P after)
    {before after : State} (h : M.Reaches before after) (initial : P before) : P after := by
  induction h with
  | refl => exact initial
  | tail _ last ih =>
      obtain ⟨_, _, step⟩ := last
      exact preserve step ih

end OpenSystem
end MarketMath
