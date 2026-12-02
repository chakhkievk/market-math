import MarketMath.Core.Order
import Mathlib.Data.Set.Basic

/-! # Priority

A priority is any strict relation on resting interest that tells which interest must be
served first. Venues differ: price-time, price-display-time, pro-rata classes, and
others. The universal layer asks only one thing of a priority: it *refines price*. A
strictly better price must come first.

From that alone, a selection that skips nothing of higher priority executes at the
best available price (`selection_at_best_price`). Best-price execution is a consequence
of any price-refining priority; no venue needs to state it as an axiom.
-/

namespace MarketMath.Core

universe c k

variable {Interest : Type c} {K : Type k}

/-- `precedes` refines price priority on one side when strictly better prices always
come first. -/
def RefinesPrice [LT K] (side : Side) (price : Interest → Option K)
    (precedes : Interest → Interest → Prop) : Prop :=
  ∀ ⦃x y⦄, Order.BetterPrice side (price x) (price y) → precedes x y

/-- A selection from an eligible set that skips nothing of strictly higher priority. -/
def RespectsPriority (precedes : Interest → Interest → Prop) (eligible : Set Interest)
    (selected : Interest) : Prop :=
  selected ∈ eligible ∧ ∀ ⦃candidate⦄, candidate ∈ eligible → ¬ precedes candidate selected

theorem selection_at_best_price [LT K] {side : Side} {price : Interest → Option K}
    {precedes : Interest → Interest → Prop} (refines : RefinesPrice side price precedes)
    {eligible : Set Interest} {selected : Interest}
    (respects : RespectsPriority precedes eligible selected) :
    ∀ ⦃candidate⦄, candidate ∈ eligible →
      ¬ Order.BetterPrice side (price candidate) (price selected) :=
  fun _ mem better => respects.2 mem (refines better)

end MarketMath.Core
