import MarketMath.Foundations.OpenSystem

namespace MarketMath

universe c a

/-- A scoped clause on a view of concrete evidence. A projection may have
several values. An in-scope event must have a view and every such view must
satisfy the clause. -/
structure Clause (Concrete : Type c) (View : Type a) where
  applies : Concrete → Prop
  projects : Concrete → View → Prop
  required : View → Prop

namespace Clause

variable {Concrete : Type c} {View : Type a}

def Holds (rule : Clause Concrete View) (event : Concrete) : Prop :=
  rule.applies event →
    (∃ view, rule.projects event view) ∧
    ∀ view, rule.projects event view → rule.required view

theorem entails_on_view (rule : Clause Concrete View) {event : Concrete} {view : View}
    (h : rule.Holds event) (applies : rule.applies event)
    (projects : rule.projects event view) : rule.required view :=
  (h applies).2 view projects

end Clause
end MarketMath
