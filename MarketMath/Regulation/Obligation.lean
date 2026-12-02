import Mathlib.Data.Set.Basic

namespace MarketMath

universe a c

/-- Applicability and required conduct are predicates over a context and the actor's conduct.
Legal interpretation and jurisdiction supply the context. -/
structure Obligation (Context : Type c) (Conduct : Type a) where
  applies : Context → Prop
  required : Context → Set Conduct

namespace Obligation

variable {Context : Type c} {Conduct : Type a}

def Breach (rule : Obligation Context Conduct) (context : Context) (event : Conduct) : Prop :=
  rule.applies context ∧ event ∉ rule.required context

def MechanicallyEnforced (rule : Obligation Context Conduct)
    (possible : Context → Set Conduct) : Prop :=
  ∀ ⦃context⦄, rule.applies context → possible context ⊆ rule.required context

theorem not_mechanicallyEnforced_of_possible_breach (rule : Obligation Context Conduct)
    (possible : Context → Set Conduct) {context : Context} {event : Conduct}
    (observed : event ∈ possible context) (breach : rule.Breach context event) :
    ¬ rule.MechanicallyEnforced possible :=
  fun enforced => breach.2 (enforced breach.1 observed)

end Obligation
end MarketMath
