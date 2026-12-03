import MarketMath.Pricing.Limit
import MarketMath.Pricing.Spread
import MarketMath.Pricing.Asymptotics
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # The Black–Scholes limit

**Theorem (`crr_put_converges`).** For `S₀ > 0`, `σ > 0` and `T > 0`, the CRR put price on
`n + 1` periods (`u = e^{a}`, `d = e^{-a}`, `a = σ √(T/(n+1))`, `R = e^{rT/(n+1)}`) converges
to the Black–Scholes put `e^{-rT} ∫ max(K - S₀ eˣ, 0) dN((r - σ²/2)T, σ²T)`.

**Corollary (`crr_call_converges`).** The CRR call price converges to
`bsPut + S₀ - K e^{-rT}`, by the exact put–call parity.

The proof:

1. the CRR put price is `e^{-rT}` times the integral of the put payoff against `logLaw`
   (`put_value_eq_integral`);
2. `N (φ_N(t) - 1) → i t (r - σ²/2) T - t² σ² T / 2` for the characteristic function
   `φ_N(t) = q e^{iat} + (1 - q) e^{-iat}`, from the five limits in `Asymptotics`
   (`tendsto_scaled_charFactor`);
3. `(1 + c/N + o(1/N))^N → e^c` gives convergence of characteristic functions to the
   Gaussian's, and Lévy's continuity theorem gives weak convergence (`tendsto_laws`);
4. the put payoff is bounded and continuous, so the prices converge.
-/

namespace MarketMath.Pricing.LimitProof

open Filter Topology MeasureTheory ProbabilityTheory Complex Finset
open MarketMath.Pricing.Binomial MarketMath.Pricing.Limit MarketMath.Pricing.Asymptotics

variable {S₀ K r σ T : ℝ}

/-! ## Step 1: the put price as an integral -/

theorem integral_finset_sum_finite {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (bound : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  have integrable : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], Integrable f ρ := fun ρ _ =>
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact bound x)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s notMem ih =>
      rw [sum_insert notMem, sum_insert notMem, integral_add_measure (integrable _) (integrable _), ih]

/-- The put payoff on log-prices. -/
noncomputable def putLog (S₀ K : ℝ) (x : ℝ) : ℝ := max (K - S₀ * Real.exp x) 0

theorem putLog_continuous (S₀ K : ℝ) : Continuous (putLog S₀ K) := by
  unfold putLog; fun_prop

theorem putLog_bound (hS : 0 < S₀) (x : ℝ) : |putLog S₀ K x| ≤ |K| := by
  unfold putLog
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (abs_nonneg K)
  have : 0 ≤ S₀ * Real.exp x := by positivity
  linarith [le_abs_self K]

theorem integral_logLaw (g : Grid) (a : ℝ) (n : ℕ) (q0 : 0 ≤ g.q) (q1 : g.q ≤ 1) (f : ℝ → ℝ)
    (hf : Continuous f) (C : ℝ) (bound : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(logLaw g a n) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k)) *
        f ((2 * (k : ℝ) - n) * a) := by
  have weight : ∀ k ∈ range (n + 1), 0 ≤ (n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k)) :=
    fun k _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg q0 _) (pow_nonneg (by linarith) _))
  have : ∀ k : ℕ, IsFiniteMeasure (ENNReal.ofReal ((n.choose k : ℝ) * (g.q ^ k * (1 - g.q) ^ (n - k))) •
      Measure.dirac ((2 * (k : ℝ) - n) * a)) :=
    fun k => ⟨by simp [ENNReal.mul_lt_top, ENNReal.ofReal_lt_top]⟩
  rw [logLaw, integral_finset_sum_finite _ _ f hf C bound]
  apply sum_congr rfl
  intro k hk
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weight k hk), smul_eq_mul]

theorem put_value_eq_integral (hσ : 0 < σ) (hT : 0 < T) (hS : 0 < S₀) (n : ℕ)
    (q0 : 0 ≤ (crrGrid r σ T hσ hT n).q) (q1 : (crrGrid r σ T hσ hT n).q ≤ 1) :
    (crrGrid r σ T hσ hT n).value (fun x => max (K - x) 0) (n + 1) S₀ =
      Real.exp (-(r * T)) * ∫ x, putLog S₀ K x ∂(logLaw (crrGrid r σ T hσ hT n) (step σ T n) (n + 1)) := by
  set g := crrGrid r σ T hσ hT n
  rw [integral_logLaw g _ _ q0 q1 _ (putLog_continuous S₀ K) |K| (putLog_bound hS), g.value_closed_form]
  have hR : g.R ^ (n + 1) = Real.exp (r * T) := by
    have := discount_pow r T (n + 1) (Nat.succ_ne_zero n)
    simpa [g, crrGrid, symmetric] using this
  rw [hR, Real.exp_neg, div_eq_inv_mul, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have point : S₀ * g.u ^ k * g.d ^ (n + 1 - k) = S₀ * Real.exp ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) * step σ T n) := by
    simp only [g, crrGrid, symmetric]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast [Nat.cast_sub hkn]
    simp only [step, N]
    ring
  rw [point]
  simp only [putLog]
  ring

/-! ## Step 2: expansion of the characteristic factor -/

/-- The weight `q` of the CRR grid. -/
noncomputable def weight (r σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (n : ℕ) : ℝ := (crrGrid r σ T hσ hT n).q

theorem two_weight_sub_one (hσ : 0 < σ) (hT : 0 < T) (n : ℕ) :
    2 * weight r σ T hσ hT n - 1 =
      (2 * Real.exp (r * T / N n) - Real.exp (step σ T n) - Real.exp (-step σ T n)) /
        (Real.exp (step σ T n) - Real.exp (-step σ T n)) := by
  have hpos : 0 < Real.exp (step σ T n) - Real.exp (-step σ T n) := by
    have := step_pos hσ hT n
    rw [sub_pos]; exact Real.exp_lt_exp.mpr (by linarith)
  have hq : weight r σ T hσ hT n * (Real.exp (step σ T n) - Real.exp (-step σ T n)) =
      Real.exp (r * T / N n) - Real.exp (-step σ T n) := by
    show ((Real.exp (r * T / N n) - Real.exp (-step σ T n)) /
      (Real.exp (step σ T n) - Real.exp (-step σ T n))) * _ = _
    exact div_mul_cancel₀ _ hpos.ne'
  rw [eq_div_iff hpos.ne']
  linear_combination 2 * hq

/-- `N (2q - 1) sin(a t) → t (r - σ²/2) T`. -/
theorem tendsto_imag (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) :
    Tendsto (fun n => N n * (2 * weight r σ T hσ hT n - 1) * Real.sin (step σ T n * t)) atTop
      (𝓝 (t * ((r - σ ^ 2 / 2) * T))) := by
  have num : Tendsto (fun n => N n * (2 * Real.exp (r * T / N n) - Real.exp (step σ T n) -
      Real.exp (-step σ T n))) atTop (𝓝 (2 * (r * T) - σ ^ 2 * T)) := by
    have := ((tendsto_growth (T := T) r).const_mul 2).sub (tendsto_cosh (σ := σ) hT)
    refine this.congr fun n => ?_
    ring
  have combined := (num.mul (tendsto_sin_div hσ hT t)).div (tendsto_sinh_div hσ hT) two_ne_zero
  have target : (2 * (r * T) - σ ^ 2 * T) * t / 2 = t * ((r - σ ^ 2 / 2) * T) := by ring
  rw [← target]
  refine combined.congr fun n => ?_
  have ha := step_pos hσ hT n
  have hpos : 0 < Real.exp (step σ T n) - Real.exp (-step σ T n) := by
    rw [sub_pos]; exact Real.exp_lt_exp.mpr (by linarith)
  simp only [Pi.div_apply]
  rw [two_weight_sub_one hσ hT n]
  field_simp

/-- The characteristic factor `q e^{iat} + (1 - q) e^{-iat}`. -/
noncomputable def charFactor (r σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) (n : ℕ) : ℂ :=
  (weight r σ T hσ hT n : ℂ) * cexp (step σ T n * t * I) +
    (1 - (weight r σ T hσ hT n : ℂ)) * cexp (-(step σ T n * t) * I)

theorem charFactor_sub_one (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) (n : ℕ) :
    charFactor r σ T hσ hT t n - 1 =
      ((Real.cos (step σ T n * t) - 1 : ℝ) : ℂ) +
        ((2 * weight r σ T hσ hT n - 1) * Real.sin (step σ T n * t) : ℝ) * I := by
  have e₁ : cexp ((step σ T n : ℂ) * t * I) =
      (Real.cos (step σ T n * t) : ℂ) + (Real.sin (step σ T n * t) : ℂ) * I := by
    rw [show (step σ T n : ℂ) * t * I = ((step σ T n * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e₂ : cexp (-((step σ T n : ℂ) * t) * I) =
      (Real.cos (step σ T n * t) : ℂ) - (Real.sin (step σ T n * t) : ℂ) * I := by
    rw [show -((step σ T n : ℂ) * t) * I = ((-(step σ T n * t) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp only [charFactor]
  rw [e₁, e₂]
  push_cast
  ring

/-- **The expansion.** `N (φ_N(t) - 1) → -t² σ² T / 2 + i t (r - σ²/2) T`. -/
theorem tendsto_scaled_charFactor (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) :
    Tendsto (fun n => (N n : ℂ) * (charFactor r σ T hσ hT t n - 1)) atTop
      (𝓝 (((-(t ^ 2 * (σ ^ 2 * T)) / 2 : ℝ) : ℂ) + ((t * ((r - σ ^ 2 / 2) * T) : ℝ) : ℂ) * I)) := by
  have re := (Complex.continuous_ofReal.tendsto _).comp (tendsto_cos (σ := σ) hT t)
  have im := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_imag (r := r) hσ hT t)).mul_const I
  refine (re.add im).congr fun n => ?_
  rw [charFactor_sub_one]
  simp only [Function.comp_apply]
  push_cast
  ring

/-! ## Step 3: convergence of characteristic functions and of the laws -/

theorem littleO_of_tendsto_mul {F : ℕ → ℂ} {C : ℂ}
    (h : Tendsto (fun m : ℕ => (m : ℂ) * (F m - 1)) atTop (𝓝 C)) :
    (fun m : ℕ => F m - (1 + C / m)) =o[atTop] fun m : ℕ => 1 / (m : ℂ) := by
  have h0 : Tendsto (fun m : ℕ => (m : ℂ) * (F m - 1) - C) atTop (𝓝 0) := by
    simpa using h.sub_const C
  have small := (Asymptotics.isLittleO_one_iff ℂ).mpr h0
  have prod := small.mul_isBigO (Asymptotics.isBigO_refl (fun m : ℕ => 1 / (m : ℂ)) atTop)
  refine (prod.congr' ?_ ?_)
  · filter_upwards [eventually_ne_atTop 0] with m hm
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp
    ring
  · exact Eventually.of_forall fun m => one_mul _

/-- The variance as a nonnegative real. -/
theorem variance_coe (hσ : 0 < σ) (hT : 0 < T) : (((σ ^ 2 * T).toNNReal : ℝ)) = σ ^ 2 * T :=
  Real.coe_toNNReal _ (by positivity)

/-- `φ_N(t)^N → charFun of the Gaussian`. -/
theorem tendsto_charFactor_pow (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) :
    Tendsto (fun n => charFactor r σ T hσ hT t n ^ (n + 1)) atTop
      (𝓝 (charFun (gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal) t)) := by
  set C : ℂ := ((-(t ^ 2 * (σ ^ 2 * T)) / 2 : ℝ) : ℂ) + ((t * ((r - σ ^ 2 / 2) * T) : ℝ) : ℂ) * I
  let F : ℕ → ℂ := fun m => charFactor r σ T hσ hT t (m - 1)
  have shifted : Tendsto (fun m : ℕ => (m : ℂ) * (F m - 1)) atTop (𝓝 C) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine (tendsto_scaled_charFactor (r := r) hσ hT t).congr fun n => ?_
    simp only [F, N, Nat.add_sub_cancel]
    push_cast; ring
  have power := tendsto_pow_exp_of_isLittleO_sub_add_div C (littleO_of_tendsto_mul shifted)
  rw [← Filter.tendsto_add_atTop_iff_nat 1] at power
  have gauss : charFun (gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal) t = cexp C := by
    rw [charFun_gaussianReal, variance_coe hσ hT]
    congr 1
    simp only [C]
    push_cast
    ring
  rw [gauss]
  exact power.congr fun n => rfl

/-- Eventually the CRR weight lies in `[0, 1]`. -/
theorem eventually_weight_mem (hσ : 0 < σ) (hT : 0 < T) :
    ∀ᶠ n in atTop, 0 ≤ weight r σ T hσ hT n ∧ weight r σ T hσ hT n ≤ 1 := by
  filter_upwards [tendsto_N.eventually_ge_atTop ((r * T) ^ 2 / (σ ^ 2 * T))] with n hn
  have hN := N_pos n
  have ha := step_pos hσ hT n
  have hsq := N_mul_step_sq (σ := σ) hT n
  have hvar : 0 < σ ^ 2 * T := by positivity
  have small : |r * T / N n| ≤ step σ T n := by
    have sq : (r * T / N n) ^ 2 ≤ step σ T n ^ 2 := by
      have hstep : step σ T n ^ 2 = σ ^ 2 * T / N n := by
        rw [eq_div_iff hN.ne', mul_comm]; exact hsq
      rw [hstep, div_pow, div_le_div_iff₀ (by positivity) hN]
      rw [div_le_iff₀ hvar] at hn
      nlinarith [mul_le_mul_of_nonneg_right hn hN.le]
    have := sq_le_sq.mp sq
    rwa [abs_of_pos ha] at this
  obtain ⟨lo, hi⟩ := abs_le.mp small
  set g := crrGrid r σ T hσ hT n
  have low : g.d ≤ g.R := Real.exp_le_exp.mpr (by simpa [step, N] using lo)
  have high : g.R ≤ g.u := Real.exp_le_exp.mpr (by simpa [step, N] using hi)
  show 0 ≤ g.q ∧ g.q ≤ 1
  exact ⟨g.q_nonneg low, by linarith [g.one_sub_q_nonneg high]⟩

/-- The CRR laws as probability measures, with a default before the weight is in range. -/
noncomputable def law (r σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (n : ℕ) : ProbabilityMeasure ℝ :=
  if h : 0 ≤ weight r σ T hσ hT n ∧ weight r σ T hσ hT n ≤ 1 then
    ⟨logLaw (crrGrid r σ T hσ hT n) (step σ T n) (n + 1),
      logLaw_isProbability _ _ _ h.1 h.2⟩
  else ⟨Measure.dirac 0, inferInstance⟩

noncomputable def gaussianLimit (r σ T : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal, inferInstance⟩

theorem law_eventually (hσ : 0 < σ) (hT : 0 < T) :
    ∀ᶠ n in atTop, (law r σ T hσ hT n : Measure ℝ) =
      logLaw (crrGrid r σ T hσ hT n) (step σ T n) (n + 1) := by
  filter_upwards [eventually_weight_mem (r := r) hσ hT] with n h
  simp [law, h]

/-- **Weak convergence of the CRR laws to the Gaussian** (Lévy). -/
theorem tendsto_laws (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (law r σ T hσ hT) atTop (𝓝 (gaussianLimit r σ T)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  refine (tendsto_charFactor_pow (r := r) hσ hT t).congr' ?_
  filter_upwards [law_eventually (r := r) hσ hT, eventually_weight_mem (r := r) hσ hT] with n hlaw hq
  rw [hlaw, charFun_logLaw _ _ _ hq.1 hq.2]
  simp only [charFactor, weight]

/-! ## Step 4: the price limit -/

/-- **The Black–Scholes limit.** -/
theorem crr_put_converges (hS : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) :
    CRRPutConvergesToBS S₀ K r σ T hσ hT := by
  have weak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_laws (r := r) hσ hT))
    (BoundedContinuousFunction.ofNormedAddCommGroup (putLog S₀ K) (putLog_continuous S₀ K) |K|
      fun x => by rw [Real.norm_eq_abs]; exact putLog_bound hS x)
  have limit := weak.const_mul (Real.exp (-(r * T)))
  unfold CRRPutConvergesToBS bsPut
  refine limit.congr' ?_
  filter_upwards [law_eventually (r := r) hσ hT, eventually_weight_mem (r := r) hσ hT] with n hlaw hq
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [hlaw, put_value_eq_integral hσ hT hS n hq.1 hq.2]

/-- The Black–Scholes call, from the put by parity. -/
noncomputable def bsCall (S₀ K r σ T : ℝ) : ℝ := bsPut S₀ K r σ T + S₀ - K * Real.exp (-(r * T))

/-- **The Black–Scholes limit for the call.** -/
theorem crr_call_converges (hS : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun n : ℕ => (crrGrid r σ T hσ hT n).value (fun x => max (x - K) 0) (n + 1) S₀) atTop
      (𝓝 (bsCall S₀ K r σ T)) := by
  have put := (crr_put_converges (K := K) (r := r) hS hσ hT).add_const (S₀ - K * Real.exp (-(r * T)))
  unfold bsCall
  rw [show bsPut S₀ K r σ T + S₀ - K * Real.exp (-(r * T)) =
    bsPut S₀ K r σ T + (S₀ - K * Real.exp (-(r * T))) by ring]
  refine put.congr fun n => ?_
  have parity := (crrGrid r σ T hσ hT n).put_call_parity K (n + 1) S₀
  have hR : (crrGrid r σ T hσ hT n).R ^ (n + 1) = Real.exp (r * T) := by
    have := discount_pow r T (n + 1) (Nat.succ_ne_zero n)
    simpa [crrGrid, symmetric] using this
  rw [hR, div_eq_mul_inv, ← Real.exp_neg] at parity
  linarith

end MarketMath.Pricing.LimitProof
