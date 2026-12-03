import MarketMath.Pricing.Binomial
import Mathlib.Tactic.NormNum

/-! # Witness: a one-period call

Price 100, up factor 6/5, down factor 4/5, no interest. The weight is `q = 1/2`, and a
call struck at 100 is worth exactly 10. Every hypothesis of the replication and
uniqueness theorems holds here.
-/

namespace MarketMath.Examples.BlackScholes

open MarketMath.Pricing.Binomial

noncomputable def grid : Grid := ⟨6 / 5, 4 / 5, 1, by norm_num, by norm_num⟩

noncomputable def call (strike : ℝ) (s : ℝ) : ℝ := max (s - strike) 0

theorem grid_weight : grid.q = 1 / 2 := by
  norm_num [Grid.q, grid]

theorem one_period_call_price : grid.value (call 100) 1 100 = 10 := by
  simp only [Grid.value, grid_weight]
  norm_num [grid, call]

theorem one_period_call_replicates (history : List Bool) (full : history.length = 1) :
    grid.wealth 100 (grid.value (call 100) 1 100) (grid.hedge (call 100) 1 100) history =
      call 100 (grid.price 100 history) :=
  grid.replicates (call 100) 1 (by norm_num) (by norm_num [grid]) (by norm_num [grid]) history full

end MarketMath.Examples.BlackScholes
