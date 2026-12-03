import MarketMath.Pricing.Spread
import MarketMath.Examples.BlackScholesMarket

/-! # Witness: the one-period call with a spread

Same grid and call as `Examples` (price 100, factors 6/5 and 4/5, no interest), but the
hedger crosses a half-spread of `1/100` on its first trade. Then:

* starting from the frictionless price 10 cannot replicate the call
  (`frictionless_price_fails`);
* starting from `10 + 1/200`, the CRR value plus the cost of the first trade, the same
  hedge replicates exactly on both paths (`spread_price_replicates`).

The lower bound of `cost_replication_lower_bound` is attained here.
-/

namespace MarketMath.Examples.BlackScholesSpread

open MarketMath.Pricing.Binomial MarketMath.Examples.BlackScholes
open MarketMath.Examples.BlackScholesMarket

noncomputable def hedge : List Bool → ℝ := grid.hedge (call 100) 1 100

noncomputable def cost : List Bool → ℝ := fun history => if history = [] then 1 / 100 * |hedge []| else 0

theorem cost_nonneg (history : List Bool) : 0 ≤ cost history := by
  unfold cost; split_ifs <;> positivity

theorem frictionless_price_fails :
    ¬ ∀ history : List Bool, history.length = 1 →
      grid.costWealth 100 (grid.value (call 100) 1 100) hedge cost history =
        call 100 (grid.price 100 history) :=
  grid.spread_forbids_crr_price (call 100) 1 100 (1 / 100) hedge cost (by norm_num [grid])
    (by norm_num [grid]) (by norm_num [grid]) cost_nonneg (by norm_num) (by norm_num)
    (by rw [hedge, hedge_at_start]; norm_num) (by simp [cost])

theorem spread_price_replicates (history : List Bool) (full : history.length = 1) :
    grid.costWealth 100 (10 + 1 / 200) hedge cost history = call 100 (grid.price 100 history) := by
  match history, full with
  | [move], _ =>
      have h0 : hedge [] = 1 / 2 := hedge_at_start
      cases move <;>
        norm_num [Grid.costWealth, Grid.price, cost, h0, grid, call]

end MarketMath.Examples.BlackScholesSpread
