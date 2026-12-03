import MarketMath.Pricing.MarketHistory
import MarketMath.Examples.BlackScholes

/-! # Witness: the one-period call hedge inside a market

Holder `0` is the hedger and holder `1` the dealer. Asset `0` is the share and asset `1`
is money. The hedger starts with 10 in money, the CRR value of the call struck at 100.
It buys half a share from the dealer's offer at the quoted price 100, and interest
(`R = 1`) is paid as an external flow. This universal market history realises the hedge
along the up path. By `market_replication` the hedger's marked holdings at the new price
120 equal the call payoff, 20.
-/

namespace MarketMath.Examples.BlackScholesMarket

open MarketMath.Core MarketMath.Pricing.Binomial MarketMath.Pricing.Ledger
open MarketMath.Pricing.MarketHistory MarketMath.Examples.BlackScholes

abbrev S := MState ℕ ℕ ℕ

noncomputable def hedgerBuy : Order ℕ ℕ ℝ := ⟨0, 0, 1, .buy, some 100, 1 / 2⟩
def dealerSell : Order ℕ ℕ ℝ := ⟨1, 0, 1, .sell, some 100, 1000⟩

noncomputable def start : S :=
  ⟨Pi.single 1 (Finsupp.single 0 10), {0, 1}, fun id => if id = 0 then hedgerBuy else dealerSell,
    fun id => if id = 0 then 1 / 2 else 1000⟩

noncomputable def afterTrade : S :=
  { start with
    ledger := start.ledger + (start.tradeOf 0 1 100 (1 / 2)).movement
    remaining := Function.update (Function.update start.remaining 0 (start.remaining 0 - 1 / 2))
      1 (start.remaining 1 - 1 / 2) }

noncomputable def afterInterest : S :=
  { afterTrade with ledger := afterTrade.ledger + MarketMath.Pricing.Ledger.interest afterTrade.ledger 0 1 grid.R }

theorem hedge_at_start : grid.hedge (call 100) 1 100 [] = 1 / 2 := by
  norm_num [Grid.hedge, Grid.delta, Grid.value, Grid.price, grid, call]

theorem market_realises_the_call_hedge :
    Realises grid 100 (grid.value (call 100) 1 100) (grid.hedge (call 100) 1 100) 0 1 0 1 [true]
      afterInterest := by
  refine .round (state := start) (mid := afterTrade) true (.start ?_ ?_)
    (Or.inr ⟨0, 1, 1 / 2, ?_, rfl, rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩) rfl
  · simp [holding, start]
  · rw [one_period_call_price]; simp [holding, start]
  · refine ⟨by simp [start], by simp [start], by decide, ?_, rfl⟩
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [State.tradeOf], ?_, ?_, ?_, ?_⟩ <;>
      norm_num [State.tradeOf, start, hedgerBuy, dealerSell, Order.Accepts, Grid.price]
  · rw [hedge_at_start]; simp [holding, start]

theorem hedger_holds_the_payoff :
    marked afterInterest.ledger 0 0 1 (grid.price 100 [true]) = call 100 (grid.price 100 [true]) :=
  market_replication grid (call 100) 1 (by norm_num) (by norm_num [grid]) (by norm_num [grid])
    (by decide) (by decide) rfl market_realises_the_call_hedge

theorem payoff_is_twenty : call 100 (grid.price 100 [true]) = 20 := by
  norm_num [call, Grid.price, grid]

end MarketMath.Examples.BlackScholesMarket
