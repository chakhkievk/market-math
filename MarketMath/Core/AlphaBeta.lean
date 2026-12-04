import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Alpha and beta

An agent's marked gain over an interval splits into three parts of different nature.

Time runs in steps `0, …, n`. The instrument is marked at `p s` at step `s`. At step `s < n`
the agent trades `q s` units (bought if positive, sold if negative) at the price `c s`, and its
exposure after that trade is `e (s + 1) = e s + q s`. Its marked gain over the interval is

    G = e n · p n - e 0 · p 0 - Σ_s q s · c s.

With the average exposure `ē = (Σ_s e (s + 1)) / n` and the price moves `Δp s = p (s + 1) - p s`:

* **beta** `= ē · (p n - p 0)`: the average exposure times the market's move;
* **timing alpha** `= Σ_s (e (s + 1) - ē) · Δp s`: being more exposed before rises and less
  before falls;
* **execution alpha** `= Σ_s q s · (p s - c s)`: buying below the mark, selling above it.

Proved:

* `gain_eq` (**decomposition**): `G = beta + timing alpha + execution alpha`, exactly;
* `sum_execution_eq_zero`, `sum_timing_eq_zero` (**alpha is zero-sum**): for agents whose
  trades clear at every step (`Σ_i q i s = 0`, one price per step), their execution alphas add up
  to zero and so do their timing alphas. One agent's alpha is other agents' loss: it is edge
  (`Core/Edge`);
* `sum_beta` (**beta is shared**): their betas add up to the total supply times the market's
  move. Beta is not taken from anyone; it is the asset's own rise or fall, held by everyone.
-/

namespace MarketMath.Core.AlphaBeta

open Finset

variable {K : Type*} [Field K]

/-- Exposure after the first `s` trades. -/
def exposure (e₀ : K) (q : ℕ → K) (s : ℕ) : K := e₀ + ∑ r ∈ range s, q r

/-- Marked gain over `n` steps. -/
def gain (n : ℕ) (e₀ : K) (q c p : ℕ → K) : K :=
  exposure e₀ q n * p n - e₀ * p 0 - ∑ s ∈ range n, q s * c s

/-- Average exposure over the `n` holding periods. -/
def avgExposure (n : ℕ) (e₀ : K) (q : ℕ → K) : K := (∑ s ∈ range n, exposure e₀ q (s + 1)) / n

/-- Beta: average exposure times the market's move. -/
def beta (n : ℕ) (e₀ : K) (q p : ℕ → K) : K := avgExposure n e₀ q * (p n - p 0)

/-- Timing alpha: exposure above its average, times the moves. -/
def timing (n : ℕ) (e₀ : K) (q p : ℕ → K) : K :=
  ∑ s ∈ range n, (exposure e₀ q (s + 1) - avgExposure n e₀ q) * (p (s + 1) - p s)

/-- Execution alpha: trading against the mark. -/
def execution (n : ℕ) (q c p : ℕ → K) : K := ∑ s ∈ range n, q s * (p s - c s)

theorem exposure_succ (e₀ : K) (q : ℕ → K) (s : ℕ) :
    exposure e₀ q (s + 1) = exposure e₀ q s + q s := by
  simp [exposure, sum_range_succ, add_assoc]

/-- Holding gain plus execution: summation by parts. -/
theorem gain_eq_holding (n : ℕ) (e₀ : K) (q c p : ℕ → K) :
    gain n e₀ q c p =
      ∑ s ∈ range n, exposure e₀ q (s + 1) * (p (s + 1) - p s) + execution n q c p := by
  induction n with
  | zero => simp [gain, exposure, execution]
  | succ n ih =>
      have : gain (n + 1) e₀ q c p = gain n e₀ q c p +
          (exposure e₀ q (n + 1) * p (n + 1) - exposure e₀ q n * p n - q n * c n) := by
        simp only [gain, sum_range_succ]; ring
      rw [this, ih, sum_range_succ, execution, execution, sum_range_succ, exposure_succ]
      ring

/-- **Alpha and beta.** The marked gain is beta plus timing alpha plus execution alpha. -/
theorem gain_eq (n : ℕ) (e₀ : K) (q c p : ℕ → K) :
    gain n e₀ q c p = beta n e₀ q p + timing n e₀ q p + execution n q c p := by
  rw [gain_eq_holding]
  congr 1
  have tele : ∑ s ∈ range n, (p (s + 1) - p s) = p n - p 0 := sum_range_sub p n
  simp only [beta, timing, sub_mul, sum_sub_distrib, ← mul_sum, tele]
  ring

/-! ## Many agents -/

variable {ι : Type*} (agents : Finset ι)

/-- **Execution alpha is zero-sum.** If trades clear at every step at one price per step, the
agents' execution alphas add up to zero. -/
theorem sum_execution_eq_zero (n : ℕ) (q : ι → ℕ → K) (c p : ℕ → K)
    (clears : ∀ s, ∑ i ∈ agents, q i s = 0) :
    ∑ i ∈ agents, execution n (q i) c p = 0 := by
  simp only [execution]
  rw [sum_comm]
  exact sum_eq_zero fun s _ => by rw [← sum_mul, clears s, zero_mul]

/-- With clearing, total exposure stays at the total supply. -/
theorem sum_exposure (q : ι → ℕ → K) (e₀ : ι → K) (clears : ∀ s, ∑ i ∈ agents, q i s = 0)
    (s : ℕ) : ∑ i ∈ agents, exposure (e₀ i) (q i) s = ∑ i ∈ agents, e₀ i := by
  simp only [exposure, sum_add_distrib]
  rw [sum_comm]
  simp [clears]

/-- **Beta is shared.** The agents' betas add up to total supply times the market's move. -/
theorem sum_beta (n : ℕ) (hn : (n : K) ≠ 0) (q : ι → ℕ → K) (e₀ : ι → K) (p : ℕ → K)
    (clears : ∀ s, ∑ i ∈ agents, q i s = 0) :
    ∑ i ∈ agents, beta n (e₀ i) (q i) p = (∑ i ∈ agents, e₀ i) * (p n - p 0) := by
  simp only [beta, avgExposure, ← sum_mul, ← sum_div]
  rw [sum_comm]
  simp only [sum_exposure agents q e₀ clears, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- **Timing alpha is zero-sum.** -/
theorem sum_timing_eq_zero (n : ℕ) (hn : (n : K) ≠ 0) (q : ι → ℕ → K) (e₀ : ι → K) (p : ℕ → K)
    (clears : ∀ s, ∑ i ∈ agents, q i s = 0) :
    ∑ i ∈ agents, timing n (e₀ i) (q i) p = 0 := by
  have hold : ∀ i ∈ agents, timing n (e₀ i) (q i) p =
      ∑ s ∈ range n, exposure (e₀ i) (q i) (s + 1) * (p (s + 1) - p s) - beta n (e₀ i) (q i) p := by
    intro i _
    have tele : ∑ s ∈ range n, (p (s + 1) - p s) = p n - p 0 := sum_range_sub p n
    simp only [timing, beta, sub_mul, sum_sub_distrib, ← mul_sum, tele]
  rw [sum_congr rfl hold, sum_sub_distrib, sum_beta agents n hn q e₀ p clears, sum_comm]
  simp only [← sum_mul, sum_exposure agents q e₀ clears, ← mul_sum, sum_range_sub p n, sub_self]

end MarketMath.Core.AlphaBeta
