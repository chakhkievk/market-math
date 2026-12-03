import MarketMath.Core.Market
import MarketMath.Pricing.Binomial
import MarketMath.Pricing.Ledger

/-! # Why exact frictionless replication fails on real venues

The universal market proves that a market at rest has a strictly positive spread
(`MarketMath.Core.State.quiescent_spread`). This file turns that into a statement about
option prices.

* **Ledger.** Buying `q` at the ask `a` lowers the buyer's wealth marked at any reference
  price `m` by exactly `q (a - m)`. Selling at the bid `b` lowers it by `q (m - b)`
  (`buy_cost`, `sell_cost`). With `m` the mid price, every rebalance of size `|ΔΔ|` costs
  `|ΔΔ|` times the half-spread.
* **Pricing with costs.** On the multiplicative grid, with gross money growth
  `d ≤ R ≤ u`, suppose rebalancing at node `h` costs `κ h ≥ 0`. Then any strategy that
  pays the payoff exactly on every path must start with at least
  `value n S₀ + κ []` (`cost_replication_lower_bound`).
* **Impossibility.** If the first rebalance costs anything, the frictionless CRR price is
  strictly insufficient (`crr_price_insufficient`). With a positive half-spread `s` and a
  first hedge `Δ [] ≠ 0` the cost is `s |Δ []| > 0` (`spread_forbids_crr_price`).
* **Link to the core.** In a quiescent universal market every active bid and offer facing
  each other satisfy `bid < ask` (`quiescent_half_spread_pos`). On a market at rest the
  half-spread is never zero, so the frictionless price is never exact there.
-/

namespace MarketMath.Pricing.Spread

open MarketMath.Core MarketMath.Pricing.Binomial MarketMath.Pricing.Ledger

/-! ## Ledger: the cost of crossing the spread -/

section LedgerCost

variable {Holder Asset : Type*} [DecidableEq Asset]

theorem buy_cost (ledger : Positions Holder Asset ℝ) (trade : Trade Holder Asset ℝ)
    (distinct : trade.buyer.owner ≠ trade.seller.owner)
    (assets : trade.buyer.instrument ≠ trade.buyer.quote) (m : ℝ) :
    holding (ledger + trade.movement) trade.buyer.owner trade.buyer.instrument * m +
        holding (ledger + trade.movement) trade.buyer.owner trade.buyer.quote =
      holding ledger trade.buyer.owner trade.buyer.instrument * m +
        holding ledger trade.buyer.owner trade.buyer.quote - trade.quantity * (trade.price - m) := by
  obtain ⟨units, money⟩ := buyer_positions ledger trade distinct assets
  rw [units, money]
  ring

theorem sell_cost (ledger : Positions Holder Asset ℝ) (trade : Trade Holder Asset ℝ)
    (distinct : trade.buyer.owner ≠ trade.seller.owner)
    (assets : trade.buyer.instrument ≠ trade.buyer.quote) (m : ℝ) :
    holding (ledger + trade.movement) trade.seller.owner trade.buyer.instrument * m +
        holding (ledger + trade.movement) trade.seller.owner trade.buyer.quote =
      holding ledger trade.seller.owner trade.buyer.instrument * m +
        holding ledger trade.seller.owner trade.buyer.quote - trade.quantity * (m - trade.price) := by
  obtain ⟨units, money⟩ := seller_positions ledger trade distinct assets
  rw [units, money]
  ring

end LedgerCost

/-! ## Pricing with rebalancing costs -/

end MarketMath.Pricing.Spread

namespace MarketMath.Pricing.Binomial.Grid

variable (g : Grid)

theorem q_nonneg (low : g.d ≤ g.R) : 0 ≤ g.q :=
  div_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr g.spread.le)

theorem one_sub_q_nonneg (high : g.R ≤ g.u) : 0 ≤ 1 - g.q := by
  have pos : 0 < g.u - g.d := sub_pos.mpr g.spread
  unfold q
  rw [sub_nonneg, div_le_one pos]
  linarith

/-- Wealth when rebalancing at node `h` costs `κ h`, paid from money. -/
noncomputable def costWealth (S₀ W₀ : ℝ) (Δ κ : List Bool → ℝ) : List Bool → ℝ
  | [] => W₀
  | move :: history =>
      Δ history * g.price S₀ (move :: history) +
        (costWealth S₀ W₀ Δ κ history - Δ history * g.price S₀ history - κ history) * g.R

/-- The weighted successors recover the wealth net of the cost. -/
theorem costWealth_balance (S₀ W₀ : ℝ) (Δ κ : List Bool → ℝ) (history : List Bool) :
    g.q * g.costWealth S₀ W₀ Δ κ (true :: history) +
        (1 - g.q) * g.costWealth S₀ W₀ Δ κ (false :: history) =
      (g.costWealth S₀ W₀ Δ κ history - κ history) * g.R := by
  have hq := g.q_balances
  simp only [costWealth, price, ↓reduceIte, Bool.false_eq_true]
  linear_combination Δ history * g.price S₀ history * hq

/-- **Lower bound.** Exact replication with nonnegative costs needs at least the CRR value
plus the current rebalancing cost, at every node with periods left. -/
theorem cost_replication_lower_bound (f : ℝ → ℝ) (n : ℕ) (S₀ W₀ : ℝ) (Δ κ : List Bool → ℝ)
    (low : g.d ≤ g.R) (high : g.R ≤ g.u) (positive : 0 < g.R) (costs : ∀ h, 0 ≤ κ h)
    (pays : ∀ history : List Bool, history.length = n →
      g.costWealth S₀ W₀ Δ κ history = f (g.price S₀ history)) :
    ∀ r : ℕ, ∀ history : List Bool, history.length + (r + 1) = n →
      g.value f (r + 1) (g.price S₀ history) + κ history ≤ g.costWealth S₀ W₀ Δ κ history := by
  have hq0 := g.q_nonneg low
  have hq1 := g.one_sub_q_nonneg high
  -- Successor wealth is at least the successor value.
  have atLeast : ∀ r : ℕ, ∀ history : List Bool, history.length + r = n →
      g.value f r (g.price S₀ history) ≤ g.costWealth S₀ W₀ Δ κ history := by
    intro r
    induction r with
    | zero => intro history h; rw [pays history (by omega)]; rfl
    | succ r ih =>
        intro history h
        have up := ih (true :: history) (by simp; omega)
        have down := ih (false :: history) (by simp; omega)
        simp only [price, ↓reduceIte, Bool.false_eq_true] at up down
        have balance := g.costWealth_balance S₀ W₀ Δ κ history
        simp only [value]
        rw [div_le_iff₀ positive]
        nlinarith [mul_le_mul_of_nonneg_left up hq0, mul_le_mul_of_nonneg_left down hq1,
          costs history, mul_nonneg (costs history) positive.le]
  intro r history h
  have up := atLeast r (true :: history) (by simp; omega)
  have down := atLeast r (false :: history) (by simp; omega)
  simp only [price, ↓reduceIte, Bool.false_eq_true] at up down
  have balance := g.costWealth_balance S₀ W₀ Δ κ history
  simp only [value]
  have key : (g.q * g.value f r (g.price S₀ history * g.u) +
      (1 - g.q) * g.value f r (g.price S₀ history * g.d)) ≤
        (g.costWealth S₀ W₀ Δ κ history - κ history) * g.R := by
    rw [← balance]
    exact add_le_add (mul_le_mul_of_nonneg_left up hq0) (mul_le_mul_of_nonneg_left down hq1)
  have := (div_le_iff₀ positive).mpr key
  linarith

/-- **Impossibility.** If the first rebalance costs anything, starting from the
frictionless CRR price cannot replicate the payoff exactly. -/
theorem crr_price_insufficient (f : ℝ → ℝ) (n : ℕ) (S₀ : ℝ) (Δ κ : List Bool → ℝ)
    (low : g.d ≤ g.R) (high : g.R ≤ g.u) (positive : 0 < g.R) (costs : ∀ h, 0 ≤ κ h)
    (periods : 0 < n) (firstCost : 0 < κ []) :
    ¬ ∀ history : List Bool, history.length = n →
      g.costWealth S₀ (g.value f n S₀) Δ κ history = f (g.price S₀ history) := by
  intro pays
  have bound := g.cost_replication_lower_bound f n S₀ (g.value f n S₀) Δ κ low high positive costs pays
    (n - 1) [] (by simp; omega)
  rw [show n - 1 + 1 = n by omega] at bound
  simp only [costWealth, price] at bound
  linarith

/-- With a positive half-spread `s` and a nonzero first hedge, crossing the spread for
the first rebalance costs `s |Δ []| > 0`, so the CRR price cannot replicate exactly. -/
theorem spread_forbids_crr_price (f : ℝ → ℝ) (n : ℕ) (S₀ s : ℝ) (Δ κ : List Bool → ℝ)
    (low : g.d ≤ g.R) (high : g.R ≤ g.u) (positive : 0 < g.R) (costs : ∀ h, 0 ≤ κ h)
    (periods : 0 < n) (halfSpread : 0 < s) (firstHedge : Δ [] ≠ 0)
    (crossing : κ [] = s * |Δ []|) :
    ¬ ∀ history : List Bool, history.length = n →
      g.costWealth S₀ (g.value f n S₀) Δ κ history = f (g.price S₀ history) :=
  g.crr_price_insufficient f n S₀ Δ κ low high positive costs periods
    (by rw [crossing]; exact mul_pos halfSpread (abs_pos.mpr firstHedge))

end MarketMath.Pricing.Binomial.Grid

namespace MarketMath.Pricing.Spread

open MarketMath.Core

/-! ## The core supplies the positive spread -/

theorem quiescent_half_spread_pos {Id Holder Asset : Type*} [DecidableEq Id] [DecidableEq Asset]
    {state : State Id Holder Asset ℝ} (quiet : state.Quiescent) {buyer seller : Id}
    (activeBuyer : state.Active buyer) (activeSeller : state.Active seller) (distinct : buyer ≠ seller)
    (opposes : Order.Opposes (state.order buyer) (state.order seller)) :
    ∃ bid ask, (state.order buyer).limit = some bid ∧ (state.order seller).limit = some ask ∧
      0 < (ask - bid) / 2 := by
  obtain ⟨bid, ask, hb, ha, lt⟩ :=
    State.quiescent_spread quiet activeBuyer activeSeller distinct opposes
  exact ⟨bid, ask, hb, ha, by linarith⟩

end MarketMath.Pricing.Spread
