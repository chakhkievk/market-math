import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Elementary limits for the CRR grid

`N n = n + 1` periods, step `a n = σ √(T / N n)`, so that `N a² = σ² T` exactly. Each limit
below is proved by squeezing against an explicit Taylor bound: `Real.cos_bound`,
`Real.sin_bound`, `Real.exp_bound`, `Real.abs_exp_sub_one_sub_id_le`.
-/

namespace MarketMath.Pricing.Asymptotics

open Filter Topology

/-- Squeeze: a uniform eventual bound on the distance to `L` that tends to zero. -/
theorem tendsto_of_abs_sub_le {x e : ℕ → ℝ} {L : ℝ}
    (bound : ∀ᶠ n in atTop, |x n - L| ≤ e n) (small : Tendsto e atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    (bound.mono fun n h => by simpa [Real.norm_eq_abs] using h) small

noncomputable def N (n : ℕ) : ℝ := n + 1

theorem N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

theorem tendsto_N : Tendsto N atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem tendsto_inv_N : Tendsto (fun n => 1 / N n) atTop (𝓝 0) := by
  have := tendsto_N.inv_tendsto_atTop
  simpa only [one_div, Pi.inv_def] using this

theorem tendsto_div_N (c : ℝ) : Tendsto (fun n => c / N n) atTop (𝓝 0) := by
  have := (tendsto_const_nhds (x := c)).mul tendsto_inv_N
  simpa only [mul_zero, mul_one_div] using this

variable {σ T : ℝ}

/-- The CRR step. -/
noncomputable def step (σ T : ℝ) (n : ℕ) : ℝ := σ * Real.sqrt (T / N n)

theorem step_pos (hσ : 0 < σ) (hT : 0 < T) (n : ℕ) : 0 < step σ T n :=
  mul_pos hσ (Real.sqrt_pos.mpr (div_pos hT (N_pos n)))

theorem N_mul_step_sq (hT : 0 < T) (n : ℕ) : N n * step σ T n ^ 2 = σ ^ 2 * T := by
  have hN := N_pos n
  unfold step
  rw [mul_pow, Real.sq_sqrt (div_pos hT hN).le]
  field_simp

theorem tendsto_step : Tendsto (step σ T) atTop (𝓝 0) := by
  have h : Tendsto (fun n => Real.sqrt (T / N n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_div_N T)
    simpa [Function.comp_def] using this
  show Tendsto (fun n => σ * Real.sqrt (T / N n)) atTop (𝓝 0)
  simpa using (tendsto_const_nhds (x := σ)).mul h

theorem eventually_abs_le_one {x : ℕ → ℝ} (h : Tendsto x atTop (𝓝 0)) :
    ∀ᶠ n in atTop, |x n| ≤ 1 := by
  filter_upwards [Metric.tendsto_nhds.mp h 1 one_pos] with n hn
  rw [Real.dist_eq, sub_zero] at hn
  exact hn.le

theorem eventually_scaled_step_le (c : ℝ) : ∀ᶠ n in atTop, |step σ T n * c| ≤ 1 :=
  eventually_abs_le_one (by simpa using tendsto_step.mul_const c)

/-! ## The five limits -/

/-- `N (e^{rT/N} - 1) → rT`. -/
theorem tendsto_growth (r : ℝ) :
    Tendsto (fun n => N n * (Real.exp (r * T / N n) - 1)) atTop (𝓝 (r * T)) := by
  refine tendsto_of_abs_sub_le (e := fun n => (r * T) ^ 2 * (1 / N n)) ?_ ?_
  · filter_upwards [eventually_abs_le_one (tendsto_div_N (r * T))] with n hx
    have hN := N_pos n
    have key := Real.abs_exp_sub_one_sub_id_le hx
    have eq : N n * (Real.exp (r * T / N n) - 1) - r * T =
        N n * (Real.exp (r * T / N n) - 1 - r * T / N n) := by field_simp
    rw [eq, abs_mul, abs_of_pos hN]
    calc N n * |Real.exp (r * T / N n) - 1 - r * T / N n| ≤ N n * (r * T / N n) ^ 2 :=
          mul_le_mul_of_nonneg_left key hN.le
      _ = (r * T) ^ 2 * (1 / N n) := by field_simp
  · simpa using tendsto_inv_N.const_mul ((r * T) ^ 2)

/-- Third-order bound for the exponential near zero. -/
theorem exp_third (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (2 / 9) := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- `N (e^{a} + e^{-a} - 2) → σ² T`. -/
theorem tendsto_cosh (hT : 0 < T) :
    Tendsto (fun n => N n * (Real.exp (step σ T n) + Real.exp (-step σ T n) - 2)) atTop
      (𝓝 (σ ^ 2 * T)) := by
  refine tendsto_of_abs_sub_le (e := fun n => σ ^ 2 * T * (4 / 9) * |step σ T n|) ?_ ?_
  · filter_upwards [eventually_abs_le_one (tendsto_step (σ := σ) (T := T))] with n ha
    have hN := N_pos n
    have hsq := N_mul_step_sq (σ := σ) hT n
    set a := step σ T n
    have up := exp_third a ha
    have down := exp_third (-a) (by rwa [abs_neg])
    rw [abs_neg] at down
    have eq : N n * (Real.exp a + Real.exp (-a) - 2) - σ ^ 2 * T =
        N n * ((Real.exp a - (1 + a + a ^ 2 / 2)) + (Real.exp (-a) - (1 + -a + (-a) ^ 2 / 2))) := by
      rw [← hsq]; ring
    rw [eq, abs_mul, abs_of_pos hN]
    calc N n * |(Real.exp a - (1 + a + a ^ 2 / 2)) + (Real.exp (-a) - (1 + -a + (-a) ^ 2 / 2))|
        ≤ N n * (|a| ^ 3 * (2 / 9) + |a| ^ 3 * (2 / 9)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add up down)) hN.le
      _ = N n * a ^ 2 * (4 / 9) * |a| := by
          rw [show |a| ^ 3 = a ^ 2 * |a| by rw [pow_succ, sq_abs]]; ring
      _ = σ ^ 2 * T * (4 / 9) * |a| := by rw [hsq]
  · simpa using ((tendsto_step (σ := σ) (T := T)).abs).const_mul (σ ^ 2 * T * (4 / 9))

/-- `N (cos(a t) - 1) → -t² σ² T / 2`. -/
theorem tendsto_cos (hT : 0 < T) (t : ℝ) :
    Tendsto (fun n => N n * (Real.cos (step σ T n * t) - 1)) atTop (𝓝 (-(t ^ 2 * (σ ^ 2 * T)) / 2)) := by
  refine tendsto_of_abs_sub_le
    (e := fun n => σ ^ 2 * T * t ^ 4 * (5 / 96) * step σ T n ^ 2) ?_ ?_
  · filter_upwards [eventually_scaled_step_le (σ := σ) (T := T) t] with n hh
    have hN := N_pos n
    have hsq := N_mul_step_sq (σ := σ) hT n
    set a := step σ T n
    have key := Real.cos_bound hh
    have eq : N n * (Real.cos (a * t) - 1) - (-(t ^ 2 * (σ ^ 2 * T)) / 2) =
        N n * (Real.cos (a * t) - (1 - (a * t) ^ 2 / 2)) := by rw [← hsq]; ring
    rw [eq, abs_mul, abs_of_pos hN]
    calc N n * |Real.cos (a * t) - (1 - (a * t) ^ 2 / 2)| ≤ N n * (|a * t| ^ 4 * (5 / 96)) :=
          mul_le_mul_of_nonneg_left key hN.le
      _ = N n * a ^ 2 * t ^ 4 * (5 / 96) * a ^ 2 := by
          rw [abs_mul, mul_pow, Even.pow_abs ⟨2, rfl⟩, Even.pow_abs ⟨2, rfl⟩]
          ring
      _ = σ ^ 2 * T * t ^ 4 * (5 / 96) * a ^ 2 := by rw [hsq]
  · simpa using ((tendsto_step (σ := σ) (T := T)).pow 2).const_mul (σ ^ 2 * T * t ^ 4 * (5 / 96))

/-- `sin(a t) / a → t`. -/
theorem tendsto_sin_div (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) :
    Tendsto (fun n => Real.sin (step σ T n * t) / step σ T n) atTop (𝓝 t) := by
  refine tendsto_of_abs_sub_le (e := fun n => 2 * |t| ^ 3 * step σ T n ^ 2) ?_ ?_
  · filter_upwards [eventually_scaled_step_le (σ := σ) (T := T) t] with n hh
    have ha := step_pos hσ hT n
    set a := step σ T n
    set h := a * t
    have key := Real.sin_bound hh
    have small : |Real.sin h - h| ≤ 2 * |h| ^ 3 := by
      have h3 : |h ^ 3 / 6| ≤ |h| ^ 3 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        linarith [pow_nonneg (abs_nonneg h) 3]
      have h5 : |h| ^ 5 / 100 ≤ |h| ^ 3 := by
        have : |h| ^ 5 ≤ |h| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hh (by norm_num)
        linarith [pow_nonneg (abs_nonneg h) 5]
      calc |Real.sin h - h| = |(Real.sin h - (h - h ^ 3 / 6)) - h ^ 3 / 6| := by congr 1; ring
        _ ≤ |Real.sin h - (h - h ^ 3 / 6)| + |h ^ 3 / 6| := abs_sub _ _
        _ ≤ 2 * |h| ^ 3 := by linarith
    have eq : Real.sin h / a - t = (Real.sin h - h) / a := by field_simp; rfl
    rw [eq, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |Real.sin h - h| ≤ 2 * |h| ^ 3 := small
      _ = 2 * |t| ^ 3 * a ^ 2 * a := by
          rw [abs_mul, mul_pow, abs_of_pos ha]; ring
  · simpa using ((tendsto_step (σ := σ) (T := T)).pow 2).const_mul (2 * |t| ^ 3)

/-- `(e^{a} - e^{-a}) / a → 2`. -/
theorem tendsto_sinh_div (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun n => (Real.exp (step σ T n) - Real.exp (-step σ T n)) / step σ T n) atTop (𝓝 2) := by
  refine tendsto_of_abs_sub_le (e := fun n => 2 * step σ T n) ?_ ?_
  · filter_upwards [eventually_abs_le_one (tendsto_step (σ := σ) (T := T))] with n hab
    have ha := step_pos hσ hT n
    set a := step σ T n
    have up := Real.abs_exp_sub_one_sub_id_le hab
    have down := Real.abs_exp_sub_one_sub_id_le (x := -a) (by rwa [abs_neg])
    have eq : (Real.exp a - Real.exp (-a)) / a - 2 =
        ((Real.exp a - 1 - a) - (Real.exp (-a) - 1 - -a)) / a := by field_simp; ring
    rw [eq, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |(Real.exp a - 1 - a) - (Real.exp (-a) - 1 - -a)| ≤ a ^ 2 + (-a) ^ 2 :=
          (abs_sub _ _).trans (add_le_add up down)
      _ = 2 * a * a := by ring
  · simpa using (tendsto_step (σ := σ) (T := T)).const_mul 2

end MarketMath.Pricing.Asymptotics
