import MarketMath.Pricing.LimitProof
import Mathlib.Probability.CDF

/-! # The Black–Scholes formula in closed form

With `Φ` the standard normal distribution function,
`d₁ = (log(S₀/K) + (r + σ²/2) T) / (σ √T)` and `d₂ = d₁ - σ √T`:

* `bsPut_closed_form`: `bsPut = K e^{-rT} Φ(-d₂) - S₀ Φ(-d₁)`;
* `bsCall_closed_form`: `bsCall = S₀ Φ(d₁) - K e^{-rT} Φ(d₂)`.

With `crr_put_converges` and `crr_call_converges`, the CRR prices converge to these
formulas. The proof writes the Gaussian integral with its density, splits it at
`log(K/S₀)`, completes the square (`exp_mul_pdf`) and standardises the distribution
functions (`gaussian_Iic_standard`).
-/

namespace MarketMath.Pricing.ClosedForm

open MeasureTheory ProbabilityTheory Set Real
open MarketMath.Pricing.Limit MarketMath.Pricing.LimitProof

/-- The standard normal distribution function. -/
noncomputable def Φ (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-! ## Gaussian facts -/

theorem pdf_nonneg (μ : ℝ) (v : NNReal) (x : ℝ) : 0 ≤ gaussianPDFReal μ v x :=
  gaussianPDFReal_nonneg μ v x

/-- Completing the square. -/
theorem exp_mul_pdf (μ : ℝ) (v : NNReal) (x : ℝ) :
    gaussianPDFReal μ v x * Real.exp x =
      Real.exp (μ + v / 2) * gaussianPDFReal (μ + v) v x := by
  by_cases hv : (v : ℝ) = 0
  · have : v = 0 := NNReal.coe_eq_zero.mp hv
    subst this
    simp [gaussianPDFReal]
  · simp only [gaussianPDFReal]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring

/-- Gaussian mass of a half-line, as an integral of the density. -/
theorem gaussian_Iic_eq (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    (gaussianReal μ v).real (Iic y) = ∫ x in Iic y, gaussianPDFReal μ v x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral μ hv, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic fun x _ => pdf_nonneg μ v x

/-- Standardisation: `N(μ, v)(x ≤ y) = Φ((y - μ)/√v)`. -/
theorem gaussian_Iic_standard (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    (gaussianReal μ v).real (Iic y) = Φ ((y - μ) / Real.sqrt v) := by
  have hpos : 0 < Real.sqrt v := Real.sqrt_pos.mpr (lt_of_le_of_ne v.2 (Ne.symm (NNReal.coe_ne_zero.mpr hv)))
  have law : (gaussianReal 0 1).map (fun z => Real.sqrt v * z + μ) = gaussianReal μ v := by
    have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v)
    rw [show (fun z => Real.sqrt v * z + μ) = (· + μ) ∘ (Real.sqrt v * ·) from rfl,
      ← Measure.map_map (g := (· + μ)) (f := (Real.sqrt v * ·)) (by fun_prop) (by fun_prop), h1,
      gaussianReal_map_add_const]
    congr 1
    · simp
    · ext; simp
  rw [Φ, cdf_eq_real, ← law, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext z
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hpos]
  constructor <;> intro h <;> linarith [mul_comm (Real.sqrt v) z]

/-- Symmetry: `Φ(-x) = 1 - Φ(x)`. -/
theorem Φ_neg (x : ℝ) : Φ (-x) = 1 - Φ x := by
  have hne : (1 : NNReal) ≠ 0 := one_ne_zero
  have := nullSingletonClass_gaussianReal (μ := 0) hne
  have sym : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  rw [Φ, Φ, cdf_eq_real, cdf_eq_real]
  have flip : (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ici x) := by
    conv_lhs => rw [← sym]
    rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2
    ext z
    simp
  rw [flip, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def,
    measureReal_def, measure_congr Iio_ae_eq_Iic]

/-! ## The closed form -/

/-- `d₁` of Black–Scholes. -/
noncomputable def d₁ (S₀ K r σ T : ℝ) : ℝ :=
  (Real.log (S₀ / K) + (r + σ ^ 2 / 2) * T) / (σ * Real.sqrt T)

/-- `d₂ = d₁ - σ √T`. -/
noncomputable def d₂ (S₀ K r σ T : ℝ) : ℝ := d₁ S₀ K r σ T - σ * Real.sqrt T

variable {S₀ K r σ T : ℝ}

theorem putLog_eq_indicator (hS : 0 < S₀) (hK : 0 < K) (x : ℝ) :
    putLog S₀ K x = (Iic (Real.log (K / S₀))).indicator (fun x => K - S₀ * Real.exp x) x := by
  unfold putLog
  by_cases hx : x ≤ Real.log (K / S₀)
  · rw [indicator_of_mem (by simpa using hx)]
    apply max_eq_left
    have : Real.exp x ≤ K / S₀ := by
      rw [← Real.exp_log (div_pos hK hS)]; exact Real.exp_le_exp.mpr hx
    rw [le_div_iff₀ hS] at this
    linarith
  · rw [indicator_of_notMem (by simpa using hx)]
    apply max_eq_right
    have : K / S₀ < Real.exp x := by
      rw [← Real.exp_log (div_pos hK hS)]; exact Real.exp_lt_exp.mpr (not_le.mp hx)
    rw [div_lt_iff₀ hS] at this
    linarith

/-- **Closed form of the put**, before standardisation. -/
theorem bsPut_gaussian (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    bsPut S₀ K r σ T =
      K * Real.exp (-(r * T)) * (gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal).real
          (Iic (Real.log (K / S₀))) -
        S₀ * (gaussianReal ((r - σ ^ 2 / 2) * T + (σ ^ 2 * T).toNNReal) (σ ^ 2 * T).toNNReal).real
          (Iic (Real.log (K / S₀))) := by
  set v : NNReal := (σ ^ 2 * T).toNNReal
  set m := (r - σ ^ 2 / 2) * T
  set c := Real.log (K / S₀)
  have hv : v ≠ 0 := by
    simp only [v, ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hvr : (v : ℝ) = σ ^ 2 * T := variance_coe hσ hT
  have pdfInt : ∀ μ, IntegrableOn (gaussianPDFReal μ v) (Iic c) :=
    fun μ => (integrable_gaussianPDFReal μ v).integrableOn
  have tilted : IntegrableOn (fun x => gaussianPDFReal m v x * Real.exp x) (Iic c) := by
    have scaled : IntegrableOn (fun x => Real.exp (m + v / 2) * gaussianPDFReal (m + v) v x) (Iic c) :=
      (pdfInt (m + v)).const_mul (Real.exp (m + v / 2))
    exact IntegrableOn.congr_fun scaled (fun x _ => (exp_mul_pdf m v x).symm) measurableSet_Iic
  unfold bsPut
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have split : ∫ x, gaussianPDFReal m v x * max (K - S₀ * Real.exp x) 0 =
      K * (∫ x in Iic c, gaussianPDFReal m v x) -
        S₀ * (∫ x in Iic c, gaussianPDFReal m v x * Real.exp x) := by
    have eq : (fun x => gaussianPDFReal m v x * max (K - S₀ * Real.exp x) 0) =
        (Iic c).indicator (fun x => K * gaussianPDFReal m v x - S₀ * (gaussianPDFReal m v x * Real.exp x)) := by
      funext x
      have := putLog_eq_indicator hS hK x
      simp only [putLog] at this
      rw [this]
      by_cases hx : x ∈ Iic c
      · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [eq, integral_indicator measurableSet_Iic,
      integral_sub ((pdfInt m).const_mul K) (tilted.const_mul S₀), integral_const_mul, integral_const_mul]
  rw [split]
  have tiltedInt : (∫ x in Iic c, gaussianPDFReal m v x * Real.exp x) =
      Real.exp (m + v / 2) * (∫ x in Iic c, gaussianPDFReal (m + v) v x) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ => exp_mul_pdf m v x
  rw [tiltedInt, gaussian_Iic_eq m hv c, gaussian_Iic_eq (m + v) hv c]
  have discount : Real.exp (-(r * T)) * Real.exp (m + v / 2) = 1 := by
    rw [← Real.exp_add, hvr]
    simp only [m]
    rw [show -(r * T) + ((r - σ ^ 2 / 2) * T + σ ^ 2 * T / 2) = 0 by ring, Real.exp_zero]
  calc Real.exp (-(r * T)) * (K * (∫ x in Iic c, gaussianPDFReal m v x) -
        S₀ * (Real.exp (m + v / 2) * (∫ x in Iic c, gaussianPDFReal (m + v) v x)))
      = K * Real.exp (-(r * T)) * (∫ x in Iic c, gaussianPDFReal m v x) -
          S₀ * (Real.exp (-(r * T)) * Real.exp (m + v / 2)) *
            (∫ x in Iic c, gaussianPDFReal (m + v) v x) := by
        ring
    _ = _ := by rw [discount]; ring

theorem sqrt_variance (hσ : 0 < σ) (hT : 0 < T) :
    Real.sqrt ((σ ^ 2 * T).toNNReal : ℝ) = σ * Real.sqrt T := by
  rw [variance_coe hσ hT, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]

/-- **The Black–Scholes put formula.** -/
theorem bsPut_closed_form (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    bsPut S₀ K r σ T = K * Real.exp (-(r * T)) * Φ (-d₂ S₀ K r σ T) - S₀ * Φ (-d₁ S₀ K r σ T) := by
  have hv : (σ ^ 2 * T).toNNReal ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hs : 0 < σ * Real.sqrt T := mul_pos hσ (Real.sqrt_pos.mpr hT)
  rw [bsPut_gaussian hS hK hσ hT, gaussian_Iic_standard _ hv, gaussian_Iic_standard _ hv,
    sqrt_variance hσ hT, variance_coe hσ hT]
  have logs : Real.log (K / S₀) = -Real.log (S₀ / K) := by
    rw [← Real.log_inv, inv_div]
  congr 3
  · unfold d₂ d₁
    rw [logs]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hT.le]
    ring
  · unfold d₁
    rw [logs]
    field_simp
    ring

/-- **The Black–Scholes call formula.** -/
theorem bsCall_closed_form (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    bsCall S₀ K r σ T = S₀ * Φ (d₁ S₀ K r σ T) - K * Real.exp (-(r * T)) * Φ (d₂ S₀ K r σ T) := by
  rw [bsCall, bsPut_closed_form hS hK hσ hT, Φ_neg, Φ_neg]
  ring

/-- **CRR converges to the Black–Scholes call formula.** -/
theorem crr_call_converges_to_formula (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    Filter.Tendsto
      (fun n : ℕ => (crrGrid r σ T hσ hT n).value (fun x => max (x - K) 0) (n + 1) S₀)
      Filter.atTop
      (nhds (S₀ * Φ (d₁ S₀ K r σ T) - K * Real.exp (-(r * T)) * Φ (d₂ S₀ K r σ T))) := by
  rw [← bsCall_closed_form hS hK hσ hT]
  exact crr_call_converges hS hσ hT

end MarketMath.Pricing.ClosedForm
