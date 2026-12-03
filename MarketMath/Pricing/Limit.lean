import MarketMath.Pricing.Binomial
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Towards the Black–Scholes limit

The plan: show that the CRR price on the grid `u = e^{a}`, `d = e^{-a}` with
`a = σ √(T/n)` and money growth `R = e^{rT/n}` converges, as `n → ∞`, to the
Black–Scholes price. Measures are used only as a mathematical device: the CRR weights form
a finite measure on log-prices, and the limit is a Gaussian measure. Nothing is
interpreted as a probability of market events.

Proved here:

* `value_sub`, `value_id`, `value_const`, `put_call_parity`: the CRR value is linear,
  prices the underlying at its spot, and prices a constant by discounting. Hence the exact
  parity `call - put = S - K / Rⁿ` for every `n`;
* `discount_pow`: with `R = e^{rT/n}`, `Rⁿ = e^{rT}` exactly;
* `weights_sum`: the CRR weights add up to one;
* `logLaw` is the finite measure carrying the weights at the log-price points
  `(2k - n) a`, and `charFun_logLaw` computes its characteristic function
  `(q e^{iat} + (1 - q) e^{-iat})ⁿ`.

Stated, still to prove: `CRRPutConvergesToBS`. The CRR put price converges to the
Black–Scholes put in Gaussian-integral form. The call then follows by the parity above.
-/

namespace MarketMath.Pricing.Binomial.Grid

open Finset

variable (g : Grid)

theorem value_congr {f₁ f₂ : ℝ → ℝ} (same : ∀ x, f₁ x = f₂ x) (r : ℕ) (s : ℝ) :
    g.value f₁ r s = g.value f₂ r s := by
  rw [show f₁ = f₂ from funext same]

theorem value_sub (f₁ f₂ : ℝ → ℝ) :
    ∀ (r : ℕ) (s : ℝ), g.value (fun x => f₁ x - f₂ x) r s = g.value f₁ r s - g.value f₂ r s
  | 0, s => rfl
  | r + 1, s => by
      simp only [value, value_sub f₁ f₂ r]
      ring

/-- The underlying is priced at its spot. -/
theorem value_id : ∀ (r : ℕ) (s : ℝ), g.value (fun x => x) r s = s
  | 0, s => rfl
  | r + 1, s => by
      have hR := g.growth
      have hq := g.q_balances
      simp only [value, value_id r]
      field_simp
      linear_combination s * hq

/-- A constant amount is priced by discounting. -/
theorem value_const (K : ℝ) : ∀ (r : ℕ) (s : ℝ), g.value (fun _ => K) r s = K / g.R ^ r
  | 0, s => by simp [value]
  | r + 1, s => by
      have hR := g.growth
      simp only [value, value_const K r]
      field_simp
      ring

/-- **Put–call parity**, exact for every number of periods. -/
theorem put_call_parity (K : ℝ) (r : ℕ) (s : ℝ) :
    g.value (fun x => max (x - K) 0) r s - g.value (fun x => max (K - x) 0) r s = s - K / g.R ^ r := by
  have h₁ := g.value_sub (fun x => max (x - K) 0) (fun x => max (K - x) 0) r s
  have h₂ := g.value_sub (fun x => x) (fun _ => K) r s
  rw [g.value_id, g.value_const] at h₂
  rw [← h₁, ← h₂]
  apply value_congr
  intro x
  rcases le_total x K with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- The CRR weights add up to one. -/
theorem weights_sum (r : ℕ) :
    ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (r - k)) = 1 := by
  calc ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (r - k))
      = ∑ k ∈ range (r + 1), g.q ^ k * (1 - g.q) ^ (r - k) * (r.choose k : ℝ) :=
        sum_congr rfl fun k _ => by ring
    _ = (g.q + (1 - g.q)) ^ r := (add_pow g.q (1 - g.q) r).symm
    _ = 1 := by ring

end MarketMath.Pricing.Binomial.Grid

namespace MarketMath.Pricing.Limit

open MeasureTheory ProbabilityTheory Finset Complex Filter
open MarketMath.Pricing.Binomial

/-- With `R = e^{rT/n}`, compounding over `n` periods gives exactly `e^{rT}`. -/
theorem discount_pow (r T : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Real.exp (r * T / n) ^ n = Real.exp (r * T) := by
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

/-- The symmetric grid `u = e^{a}`, `d = e^{-a}` with money growth `R`. -/
noncomputable def symmetric (a R : ℝ) (ha : 0 < a) (hR : R ≠ 0) : Grid :=
  ⟨Real.exp a, Real.exp (-a), R, Real.exp_lt_exp.mpr (by linarith), hR⟩

theorem charFun_add_finite (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    charFun (μ + ν) t = charFun μ t + charFun ν t := by
  have bounded : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Integrable (fun x : ℝ => cexp (((inner ℝ x t : ℝ) : ℂ) * I)) ρ := by
    intro ρ _
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  simp only [charFun_apply]
  exact integral_add_measure (bounded μ) (bounded ν)

theorem charFun_finset_sum_finite {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (t : ℝ) :
    charFun (∑ i ∈ s, μ i) t = ∑ i ∈ s, charFun (μ i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charFun_zero_measure]
  | insert i s notMem ih =>
      rw [sum_insert notMem, sum_insert notMem, charFun_add_finite, ih]

/-- The finite measure of CRR weights on log-prices `(2k - n) a`. -/
noncomputable def logLaw (g : Grid) (a : ℝ) (n : ℕ) : Measure ℝ :=
  ∑ k ∈ range (n + 1), ENNReal.ofReal ((n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k))) •
    Measure.dirac ((2 * (k : ℝ) - n) * a)

/-- **Characteristic function of the CRR weights.** -/
theorem charFun_logLaw (g : Grid) (a : ℝ) (n : ℕ) (q0 : 0 ≤ g.q) (q1 : g.q ≤ 1) (t : ℝ) :
    charFun (logLaw g a n) t =
      ((g.q : ℂ) * cexp (a * t * I) + (1 - (g.q : ℂ)) * cexp (-(a * t) * I)) ^ n := by
  have weight : ∀ k ∈ range (n + 1), 0 ≤ (n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k)) :=
    fun k _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg q0 _) (pow_nonneg (by linarith) _))
  have each : ∀ k ∈ range (n + 1),
      charFun (ENNReal.ofReal ((n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k))) •
        Measure.dirac ((2 * (k : ℝ) - n) * a)) t =
      ((n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k)) : ℂ) *
        cexp (((2 * (k : ℝ) - n) * a * t : ℝ) * I) := by
    intro k hk
    rw [charFun_apply, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weight k hk)]
    simp only [Complex.real_smul]
    push_cast
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have : ∀ k : ℕ, IsFiniteMeasure (ENNReal.ofReal ((n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k))) •
      Measure.dirac ((2 * (k : ℝ) - n) * a)) :=
    fun k => ⟨by simp [ENNReal.mul_lt_top, ENNReal.ofReal_lt_top]⟩
  rw [logLaw, charFun_finset_sum_finite, sum_congr rfl each, add_pow]
  · apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    rw [show ((2 * (k : ℝ) - n) * a * t : ℝ) = ((k : ℝ) * (a * t) + ((n - k : ℕ) : ℝ) * (-(a * t))) by
      push_cast [Nat.cast_sub hkn]; ring]
    push_cast
    rw [show ((k : ℂ) * ((a : ℂ) * t) + ((n - k : ℕ) : ℂ) * -((a : ℂ) * t)) * I =
        (k : ℂ) * ((a : ℂ) * t * I) + ((n - k : ℕ) : ℂ) * (-((a : ℂ) * t) * I) by ring, Complex.exp_add]
    ring

/-- The CRR weights form a probability measure. -/
theorem logLaw_univ (g : Grid) (a : ℝ) (n : ℕ) (q0 : 0 ≤ g.q) (q1 : g.q ≤ 1) :
    logLaw g a n Set.univ = 1 := by
  have weight : ∀ k ∈ range (n + 1), 0 ≤ (n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k)) :=
    fun k _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg q0 _) (pow_nonneg (by linarith) _))
  simp only [logLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg weight, g.weights_sum, ENNReal.ofReal_one]

theorem logLaw_isProbability (g : Grid) (a : ℝ) (n : ℕ) (q0 : 0 ≤ g.q) (q1 : g.q ≤ 1) :
    IsProbabilityMeasure (logLaw g a n) :=
  ⟨logLaw_univ g a n q0 q1⟩

/-- The Black–Scholes put price in Gaussian-integral form. -/
noncomputable def bsPut (S₀ K r σ T : ℝ) : ℝ :=
  Real.exp (-(r * T)) *
    ∫ x, max (K - S₀ * Real.exp x) 0 ∂(gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal)

/-- The CRR grid with `n + 1` periods over the horizon `T`. -/
noncomputable def crrGrid (r σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (n : ℕ) : Grid :=
  symmetric (σ * Real.sqrt (T / (n + 1))) (Real.exp (r * T / (n + 1)))
    (mul_pos hσ (Real.sqrt_pos.mpr (div_pos hT (by positivity)))) (Real.exp_pos _).ne'

/-- **The Black–Scholes limit (statement).** The CRR put price converges to the
Black–Scholes put. This is a precise statement still to be proved, not an axiom; nothing
in the library depends on it. -/
def CRRPutConvergesToBS (S₀ K r σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) : Prop :=
  Tendsto (fun n : ℕ => (crrGrid r σ T hσ hT n).value (fun x => max (K - x) 0) (n + 1) S₀)
    atTop (nhds (bsPut S₀ K r σ T))

end MarketMath.Pricing.Limit
