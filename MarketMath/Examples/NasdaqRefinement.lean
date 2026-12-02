import MarketMath.Markets.US.Nasdaq.Equity4.CoreRefinement
import Mathlib.Tactic.NormNum

/-! # Witness for the Nasdaq refinement

One security (`Unit`) with natural-number order identifiers. A crossing bid and offer
trade on the Nasdaq venue with no extra rule, so `venue_respects_projection` and
`nasdaq_supply_conserved` apply to a nonempty set of histories.
-/

namespace MarketMath.Examples.NasdaqRefinement

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement

abbrev Ids := Sigma fun _ : Unit => ℕ
abbrev S := State Ids ℕ ℕ ℚ

def bid : Core.Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, some 10, 5⟩
def ask : Core.Order ℕ ℕ ℚ := ⟨1, 0, 1, .sell, some 9, 3⟩

def book : S :=
  ⟨0, {⟨(), 0⟩, ⟨(), 1⟩},
    fun id => if id = ⟨(), 0⟩ then bid else ask, fun id => if id = ⟨(), 0⟩ then 5 else 3⟩

def noExtra : S → Core.Event Ids ℕ ℕ ℚ → S → Prop := fun _ _ _ => True

theorem nasdaq_trade_is_possible :
    ∃ next, (venue noExtra).system.step book (.trade ⟨(), 0⟩ ⟨(), 1⟩ (19 / 2) 3) PUnit.unit next := by
  refine ⟨_, ⟨by simp [book], by simp [book], by decide, ?_, rfl⟩,
    ⟨(), 0, 1, rfl, rfl⟩, trivial⟩
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [State.tradeOf], ?_, ?_, ?_, ?_⟩ <;>
    norm_num [State.tradeOf, book, bid, ask, Core.Order.Accepts]

end MarketMath.Examples.NasdaqRefinement
