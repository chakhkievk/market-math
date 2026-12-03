import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Duality for firm commitments

A firm commitment (a resting order, a conversion right) is a vector `v : J → K` of what
accepting one unit of it does to a holder's positions. A *bundle* accepts `w i ≥ 0` units
of each. A bundle is a gain when it leaves every asset weakly up and one strictly up: the
ledger measure (L) of `Core/Gain`.

* `price_certificate`: if a strictly positive price vector values every commitment at
  `≤ 0`, then no bundle is a gain. This is the checkable side of Stiemke's alternative;
* `venue_alternative`: for one instrument quoted at several venues, the alternative holds
  in both directions. A gain bundle exists **iff** some effective ask is `≤ 0`, or some
  effective ask is below some effective bid. Otherwise the lowest effective ask is a price
  certificate.

`Arbitrage/Networks` specialises the alternative to commitments that swap one asset for
another at a fixed rate.
-/

namespace MarketMath.Arbitrage.Duality

open Finset

section Duality

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Every asset weakly up, one strictly up. -/
def Gain (x : J → K) : Prop := (∀ j, 0 ≤ x j) ∧ ∃ j, 0 < x j

/-- Holdings change from accepting `w i` units of commitment `v i`. -/
def combine (v : ι → J → K) (w : ι → K) : J → K := fun j => ∑ i, w i * v i j

/-- Value of a holdings change at prices `p`. -/
def value (p : J → K) (x : J → K) : K := ∑ j, p j * x j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem value_combine (v : ι → J → K) (w : ι → K) (p : J → K) :
    value p (combine v w) = ∑ i, w i * value p (v i) := by
  unfold value combine
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem value_pos_of_gain {p : J → K} (pos : ∀ j, 0 < p j) {x : J → K} (gain : Gain x) :
    0 < value p x := by
  obtain ⟨nonneg, j, strict⟩ := gain
  exact Finset.sum_pos' (fun j _ => mul_nonneg (pos j).le (nonneg j))
    ⟨j, Finset.mem_univ j, mul_pos (pos j) strict⟩

/-- **Price certificate.** Strictly positive prices under which no commitment is worth
more than nothing rule out every gain bundle. -/
theorem price_certificate (v : ι → J → K) (p : J → K) (pos : ∀ j, 0 < p j)
    (fair : ∀ i, value p (v i) ≤ 0) (w : ι → K) (hw : ∀ i, 0 ≤ w i) :
    ¬ Gain (combine v w) := by
  intro gain
  have lt := value_pos_of_gain pos gain
  rw [value_combine] at lt
  have : ∑ i, w i * value p (v i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (fair i)
  linarith

end Duality

section Venues

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- One instrument, one cash asset. Buying `buy i` units at effective ask `A i` (price plus
fee) and selling `sell k` units at effective bid `B k` (price minus fee) changes holdings
by (instrument, cash). -/
def bundle (A : ι → K) (B : κ → K) (buy : ι → K) (sell : κ → K) : K × K :=
  (∑ i, buy i - ∑ k, sell k, ∑ k, sell k * B k - ∑ i, buy i * A i)

def Gain2 (x : K × K) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ (0 < x.1 ∨ 0 < x.2)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] [DecidableEq κ] in
theorem bundle_value (A : ι → K) (B : κ → K) (buy : ι → K) (sell : κ → K) (c : K) :
    c * (bundle A B buy sell).1 + (bundle A B buy sell).2 =
      ∑ i, buy i * (c - A i) + ∑ k, sell k * (B k - c) := by
  simp only [bundle, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have h1 : ∑ i, c * buy i = ∑ i, buy i * c := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∑ k, c * sell k = ∑ k, sell k * c := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2]; ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Price certificate for one instrument.** A positive price `c` between every effective
bid and every effective ask rules out every gain bundle. -/
theorem no_gain_of_price (A : ι → K) (B : κ → K) {c : K} (pos : 0 < c)
    (belowAsks : ∀ i, c ≤ A i) (aboveBids : ∀ k, B k ≤ c)
    (buy : ι → K) (sell : κ → K) (hb : ∀ i, 0 ≤ buy i) (hs : ∀ k, 0 ≤ sell k) :
    ¬ Gain2 (bundle A B buy sell) := by
  rintro ⟨x1, x2, strict⟩
  have nonpos : ∑ i, buy i * (c - A i) + ∑ k, sell k * (B k - c) ≤ 0 :=
    add_nonpos (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hb i)
        (sub_nonpos.2 (belowAsks i)))
      (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hs k)
        (sub_nonpos.2 (aboveBids k)))
  rw [← bundle_value] at nonpos
  rcases strict with s | s
  · nlinarith [mul_pos pos s]
  · nlinarith [mul_nonneg pos.le x1]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem single_sum (i : ι) (f : ι → K) : ∑ j, (if j = i then (1 : K) else 0) * f j = f i := by
  simp [ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem single_sum_one (i : ι) : ∑ j, (if j = i then (1 : K) else 0) = 1 := by
  simp

/-- **The venue alternative.** For one instrument at several venues, a gain bundle exists
iff some effective ask is `≤ 0` or some effective ask is strictly below some effective
bid. Otherwise the lowest effective ask is a price certificate. -/
theorem venue_alternative (A : ι → K) (B : κ → K) :
    (∃ buy sell, (∀ i, 0 ≤ buy i) ∧ (∀ k, 0 ≤ sell k) ∧ Gain2 (bundle A B buy sell)) ↔
      (∃ i, A i ≤ 0) ∨ ∃ i k, A i < B k := by
  constructor
  · rintro ⟨buy, sell, hb, hs, gain⟩
    by_contra hno
    simp only [not_or, not_exists, not_le, not_lt] at hno
    obtain ⟨posA, crossed⟩ := hno
    rcases isEmpty_or_nonempty ι with e | ne
    · -- no asks: a large enough price is a certificate
      refine no_gain_of_price A B (c := 1 + ∑ k, |B k|) (by positivity) (fun i => e.elim i)
        (fun k => ?_) buy sell hb hs gain
      have := Finset.single_le_sum (f := fun k => |B k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k)
      have := le_abs_self (B k)
      linarith
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty A
      refine no_gain_of_price A B (c := Finset.univ.inf' Finset.univ_nonempty A)
        (by rw [hi₀]; exact posA i₀)
        (fun i => Finset.inf'_le _ (Finset.mem_univ i))
        (fun k => Finset.le_inf' _ _ fun i _ => crossed i k) buy sell hb hs gain
  · rintro (⟨i, hi⟩ | ⟨i, k, hik⟩)
    · refine ⟨fun j => if j = i then 1 else 0, 0, fun j => by dsimp only; split_ifs <;> norm_num,
        fun _ => le_rfl, ?_⟩
      simp only [Gain2, bundle, single_sum, single_sum_one, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, sub_zero, zero_sub]
      exact ⟨zero_le_one, by linarith, Or.inl one_pos⟩
    · refine ⟨fun j => if j = i then 1 else 0, fun j => if j = k then 1 else 0,
        fun j => by dsimp only; split_ifs <;> norm_num, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp only [Gain2, bundle, single_sum, single_sum_one, sub_self]
      exact ⟨le_rfl, by linarith, Or.inr (by linarith)⟩

end Venues


end MarketMath.Arbitrage.Duality
