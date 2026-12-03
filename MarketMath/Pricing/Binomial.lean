import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Exact replication on a multiplicative price grid

The price property is not a distribution. It is a property of every path: at each
period the quoted price is multiplied by `u` or by `d`. The money account grows by the
factor `R` per period. A hedger holds `Δ` units and money `W - Δ * S`. Rebalancing at the
quoted price and earning interest gives the *self-financing* recursion

  `W' = Δ * S' + (W - Δ * S) * R`.

(`Ledger.lean` derives this recursion from the market ledger.)

With `q = (R - d) / (u - d)` (a number, not a probability):

* `replicates`: starting from `value n S₀` and holding `delta` at every node, terminal
  wealth equals the payoff `f` on **every** path of length `n`;
* `unique_price`: **any** self-financing strategy whose terminal wealth equals `f` on
  every path starts from exactly `value n S₀`. Only `u ≠ d` is needed;
* `value_closed_form`: the Cox–Ross–Rubinstein formula
  `value n S = R⁻ⁿ Σₖ C(n,k) qᵏ (1-q)ⁿ⁻ᵏ f(S uᵏ dⁿ⁻ᵏ)`.

So under this path property the price of any payoff is a theorem, and arbitrage-free
pricing is derived, not assumed.
-/

namespace MarketMath.Pricing.Binomial

open Finset

structure Grid where
  /-- Gross price factor on an up move. -/
  u : ℝ
  /-- Gross price factor on a down move. -/
  d : ℝ
  /-- Gross growth of the money account per period. -/
  R : ℝ
  spread : d < u
  growth : R ≠ 0

namespace Grid

variable (g : Grid)

/-- The replication weight. -/
noncomputable def q : ℝ := (g.R - g.d) / (g.u - g.d)

theorem u_sub_d_ne : g.u - g.d ≠ 0 := sub_ne_zero.mpr (ne_of_gt g.spread)

/-- The weight balances the money growth: `q u + (1 - q) d = R`. -/
theorem q_balances : g.q * g.u + (1 - g.q) * g.d = g.R := by
  have := g.u_sub_d_ne
  unfold q
  field_simp
  ring

/-- Value with `r` periods left at price `s`, by backward recursion. -/
noncomputable def value (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, s => f s
  | r + 1, s => (g.q * value f r (s * g.u) + (1 - g.q) * value f r (s * g.d)) / g.R

/-- The hedge with `r + 1` periods left at price `s`. -/
noncomputable def delta (f : ℝ → ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  (g.value f r (s * g.u) - g.value f r (s * g.d)) / (s * (g.u - g.d))

/-- Price after a history of moves (newest first, `true` = up). -/
noncomputable def price (S₀ : ℝ) : List Bool → ℝ
  | [] => S₀
  | move :: history => price S₀ history * (if move then g.u else g.d)

/-- Self-financing wealth along a history, for a strategy `Δ` of past histories. -/
noncomputable def wealth (S₀ W₀ : ℝ) (Δ : List Bool → ℝ) : List Bool → ℝ
  | [] => W₀
  | move :: history =>
      Δ history * g.price S₀ (move :: history) +
        (wealth S₀ W₀ Δ history - Δ history * g.price S₀ history) * g.R

/-- One period: the hedge reproduces both successor values. -/
theorem one_period (f : ℝ → ℝ) (r : ℕ) {s : ℝ} (hs : s ≠ 0) (move : Bool) :
    g.delta f r s * (s * (if move then g.u else g.d)) +
        (g.value f (r + 1) s - g.delta f r s * s) * g.R =
      g.value f r (s * (if move then g.u else g.d)) := by
  have hud := g.u_sub_d_ne
  have hR := g.growth
  have hq : g.q * (g.u - g.d) = g.R - g.d := by unfold q; field_simp
  have hx : g.delta f r s * s * (g.u - g.d) =
      g.value f r (s * g.u) - g.value f r (s * g.d) := by
    unfold delta; field_simp
  have hV : g.value f (r + 1) s * g.R =
      g.q * g.value f r (s * g.u) + (1 - g.q) * g.value f r (s * g.d) := by
    simp only [value]; field_simp
  cases move
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linear_combination hV - g.q * hx + g.delta f r s * s * hq
  · simp only [↓reduceIte]
    linear_combination hV + (1 - g.q) * hx + g.delta f r s * s * hq

/-- The hedging strategy: hold `delta` with the remaining number of periods. -/
noncomputable def hedge (f : ℝ → ℝ) (n : ℕ) (S₀ : ℝ) (history : List Bool) : ℝ :=
  g.delta f (n - history.length - 1) (g.price S₀ history)

theorem price_ne_zero {S₀ : ℝ} (hS : S₀ ≠ 0) (hu : g.u ≠ 0) (hd : g.d ≠ 0) :
    ∀ history, g.price S₀ history ≠ 0
  | [] => hS
  | move :: history => by
      simp only [price]
      exact mul_ne_zero (price_ne_zero hS hu hd history) (by cases move <;> simpa)

/-- **Replication.** Along every history of length at most `n`, the hedge's wealth is the
value with the remaining periods. -/
theorem wealth_eq_value (f : ℝ → ℝ) (n : ℕ) {S₀ : ℝ} (hS : S₀ ≠ 0) (hu : g.u ≠ 0) (hd : g.d ≠ 0) :
    ∀ history : List Bool, history.length ≤ n →
      g.wealth S₀ (g.value f n S₀) (g.hedge f n S₀) history =
        g.value f (n - history.length) (g.price S₀ history)
  | [], _ => by simp [wealth, price]
  | move :: history, short => by
      simp only [List.length_cons] at short
      have ih := wealth_eq_value f n hS hu hd history (by omega)
      have remaining : n - history.length = (n - history.length - 1) + 1 := by omega
      simp only [wealth, hedge, List.length_cons]
      rw [ih, remaining]
      have step := g.one_period f (n - history.length - 1) (g.price_ne_zero hS hu hd history) move
      simp only [price] at step ⊢
      rw [show n - (history.length + 1) = n - history.length - 1 by omega]
      exact step

theorem replicates (f : ℝ → ℝ) (n : ℕ) {S₀ : ℝ} (hS : S₀ ≠ 0) (hu : g.u ≠ 0) (hd : g.d ≠ 0)
    (history : List Bool) (full : history.length = n) :
    g.wealth S₀ (g.value f n S₀) (g.hedge f n S₀) history = f (g.price S₀ history) := by
  rw [g.wealth_eq_value f n hS hu hd history full.le, full, Nat.sub_self]
  rfl

/-- **Uniqueness of the replication price.** Any self-financing strategy whose terminal
wealth equals the payoff on every path starts from `value n S₀`. -/
theorem unique_price (f : ℝ → ℝ) (n : ℕ) (S₀ W₀ : ℝ) (Δ : List Bool → ℝ)
    (pays : ∀ history : List Bool, history.length = n → g.wealth S₀ W₀ Δ history = f (g.price S₀ history)) :
    W₀ = g.value f n S₀ := by
  have backward : ∀ r : ℕ, ∀ history : List Bool, history.length + r = n →
      g.wealth S₀ W₀ Δ history = g.value f r (g.price S₀ history) := by
    intro r
    induction r with
    | zero => intro history h; exact pays history (by omega)
    | succ r ih =>
        intro history h
        have up := ih (true :: history) (by simp; omega)
        have down := ih (false :: history) (by simp; omega)
        simp only [wealth, price, ↓reduceIte, Bool.false_eq_true] at up down
        have hR := g.growth
        have hq := g.q_balances
        simp only [value]
        rw [eq_div_iff hR, ← up, ← down]
        linear_combination (-(Δ history * g.price S₀ history)) * hq
  simpa [wealth, price] using backward n [] (by simp)

/-- The value times the money growth is a binomial sum. -/
theorem value_mul_pow (f : ℝ → ℝ) :
    ∀ (r : ℕ) (s : ℝ), g.value f r s * g.R ^ r =
      ∑ k ∈ range (r + 1), (r.choose k : ℝ) *
        (g.q ^ k * (1 - g.q) ^ (r - k) * f (s * g.u ^ k * g.d ^ (r - k)))
  | 0, s => by simp [value]
  | r + 1, s => by
      have hR := g.growth
      have unfold : g.value f (r + 1) s * g.R ^ (r + 1) =
          g.q * (g.value f r (s * g.u) * g.R ^ r) + (1 - g.q) * (g.value f r (s * g.d) * g.R ^ r) := by
        simp only [value]
        field_simp
        ring
      have up : g.q * ∑ k ∈ range (r + 1), (r.choose k : ℝ) *
            (g.q ^ k * (1 - g.q) ^ (r - k) * f (s * g.u * g.u ^ k * g.d ^ (r - k))) =
          ∑ k ∈ range (r + 1), (r.choose k : ℝ) *
            (g.q ^ (k + 1) * (1 - g.q) ^ (r - k) * f (s * g.u ^ (k + 1) * g.d ^ (r - k))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [show s * g.u * g.u ^ k * g.d ^ (r - k) = s * g.u ^ (k + 1) * g.d ^ (r - k) by ring]
        ring
      have down : (1 - g.q) * ∑ k ∈ range (r + 1), (r.choose k : ℝ) *
            (g.q ^ k * (1 - g.q) ^ (r - k) * f (s * g.d * g.u ^ k * g.d ^ (r - k))) =
          ∑ k ∈ range (r + 1), (r.choose k : ℝ) *
            (g.q ^ k * (1 - g.q) ^ (r + 1 - k) * f (s * g.u ^ k * g.d ^ (r + 1 - k))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        have : r + 1 - k = (r - k) + 1 := by have := mem_range.mp hk; omega
        rw [this, show s * g.d * g.u ^ k * g.d ^ (r - k) = s * g.u ^ k * g.d ^ (r - k + 1) by ring]
        ring
      rw [unfold, value_mul_pow f r (s * g.u), value_mul_pow f r (s * g.d), up, down,
        sum_choose_succ_mul (fun i j => g.q ^ i * (1 - g.q) ^ j * f (s * g.u ^ i * g.d ^ j)) r]
      exact add_comm _ _

/-- **Cox–Ross–Rubinstein formula.** -/
theorem value_closed_form (f : ℝ → ℝ) (r : ℕ) (s : ℝ) :
    g.value f r s =
      (∑ k ∈ range (r + 1), (r.choose k : ℝ) *
        (g.q ^ k * (1 - g.q) ^ (r - k) * f (s * g.u ^ k * g.d ^ (r - k)))) / g.R ^ r := by
  rw [eq_div_iff (pow_ne_zero _ g.growth)]
  exact g.value_mul_pow f r s

end Grid
end MarketMath.Pricing.Binomial
