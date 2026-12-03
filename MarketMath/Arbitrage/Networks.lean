import MarketMath.Arbitrage.Duality
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Commitment graphs: cycles and potentials

Many firm commitments swap one asset for another at a fixed rate: a resting order (cash
for shares at the ask, shares for cash at the bid), a conversion right (an ADR for its
ordinary shares, one share class for another), a currency quote. Such a commitment is a
directed edge `e : src e → tgt e` with a rate: give one unit of `src e`, receive
`rate e` units of `tgt e`. A family of them is a **commitment network**.

For networks the Stiemke alternative of `Certificates` becomes a statement about graphs:

* `potential_certificate`: if positive asset prices `p` satisfy `rate e · p (tgt e) ≤
  p (src e)` on every edge (a *potential*: no edge gains value), no bundle is a gain;
* `cycle_gain`: a closed walk whose rate product exceeds `1` is a gain. Sending
  `∏_{i<k} rate` units along the `k`-th edge passes everything through, and the start
  asset ends up with `∏ rate − 1` more (`cycle_net`, a telescoping sum).

So a network has a riskless gain exactly when it has a *profitable cycle*, and otherwise a
potential is the impossibility certificate. Max-product path algebra (Bellman-Ford over
products of rates) finds one or the other, and either is checked exactly.
`venue_alternative` is the special case of two-edge cycles cash → X → cash.
-/

namespace MarketMath.Arbitrage.Networks

open Finset MarketMath.Arbitrage.Duality

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]

/-- A commitment network: edge `e` gives one unit of `src e` for `rate e` units of
`tgt e`. -/
structure Network (ι J K : Type*) where
  src : ι → J
  tgt : ι → J
  rate : ι → K

/-- Holdings change from accepting one unit of edge `e`. -/
def Network.vec (N : Network ι J K) (e : ι) : J → K :=
  fun j => N.rate e * (if N.tgt e = j then 1 else 0) - (if N.src e = j then 1 else 0)

omit [Fintype ι] [DecidableEq ι] [LinearOrder K] [IsStrictOrderedRing K] in
theorem value_vec (N : Network ι J K) (p : J → K) (e : ι) :
    value p (N.vec e) = N.rate e * p (N.tgt e) - p (N.src e) := by
  simp only [value, Network.vec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [DecidableEq ι] in
/-- **Potential certificate.** Positive prices under which no edge gains value rule out
every gain bundle. -/
theorem potential_certificate (N : Network ι J K) (p : J → K) (pos : ∀ j, 0 < p j)
    (potential : ∀ e, N.rate e * p (N.tgt e) ≤ p (N.src e)) (w : ι → K) (hw : ∀ e, 0 ≤ w e) :
    ¬ Gain (combine N.vec w) :=
  price_certificate N.vec p pos (fun e => by rw [value_vec]; linarith [potential e]) w hw

/-- Units sent along the `k`-th edge of a walk `c`: the product of the earlier rates. -/
def walkWeight (N : Network ι J K) (c : ℕ → ι) (k : ℕ) : K := ∏ i ∈ range k, N.rate (c i)

/-- The bundle that sends `walkWeight k` units along the `k`-th edge, for `k < n`. -/
def cycleBundle (N : Network ι J K) (n : ℕ) (c : ℕ → ι) : ι → K :=
  fun e => ∑ k ∈ range n, if c k = e then walkWeight N c k else 0

omit [Fintype J] [LinearOrder K] [IsStrictOrderedRing K] in
theorem combine_walk (N : Network ι J K) (n : ℕ) (c : ℕ → ι) (j : J) :
    combine N.vec (cycleBundle N n c) j = ∑ k ∈ range n, walkWeight N c k * N.vec (c k) j := by
  simp only [combine, cycleBundle, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype J] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Telescoping.** Along a closed walk `s 0 → s 1 → ⋯ → s n = s 0`, the cycle bundle
changes holdings by `∏ rate − 1` units of the start asset and nothing else. -/
theorem cycle_net (N : Network ι J K) (n : ℕ) (c : ℕ → ι) (s : ℕ → J)
    (hsrc : ∀ k < n, N.src (c k) = s k) (htgt : ∀ k < n, N.tgt (c k) = s (k + 1))
    (closed : s n = s 0) (j : J) :
    combine N.vec (cycleBundle N n c) j = (walkWeight N c n - 1) * (if s 0 = j then 1 else 0) := by
  rw [combine_walk]
  have step : ∀ k ∈ range n, walkWeight N c k * N.vec (c k) j =
      walkWeight N c (k + 1) * (if s (k + 1) = j then 1 else 0) -
        walkWeight N c k * (if s k = j then 1 else 0) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    simp only [Network.vec, hsrc k hk', htgt k hk', walkWeight, Finset.prod_range_succ]
    ring
  rw [Finset.sum_congr rfl step]
  have tele := Finset.sum_range_sub
    (fun k => walkWeight N c k * (if s k = j then (1 : K) else 0)) n
  rw [tele, closed]
  simp only [walkWeight, Finset.prod_range_zero]
  ring

omit [Fintype J] in
/-- **Profitable cycle.** A closed walk with rate product above `1` gives a gain bundle. -/
theorem cycle_gain (N : Network ι J K) (n : ℕ) (c : ℕ → ι) (s : ℕ → J)
    (hsrc : ∀ k < n, N.src (c k) = s k) (htgt : ∀ k < n, N.tgt (c k) = s (k + 1))
    (closed : s n = s 0) (nonneg : ∀ e, 0 ≤ N.rate e) (profit : 1 < walkWeight N c n) :
    (∀ e, 0 ≤ cycleBundle N n c e) ∧ Gain (combine N.vec (cycleBundle N n c)) := by
  refine ⟨fun e => Finset.sum_nonneg fun k _ => ?_, fun j => ?_, s 0, ?_⟩
  · split_ifs
    · exact Finset.prod_nonneg fun i _ => nonneg _
    · exact le_rfl
  · rw [cycle_net N n c s hsrc htgt closed]
    split_ifs
    · rw [mul_one]; linarith
    · rw [mul_zero]
  · simp only [cycle_net N n c s hsrc htgt closed, ite_true, mul_one]
    linarith

/-- **Two-edge cycles are the venue case.** Buying at ask `A > 0` (rate `1/A` of shares
per unit of cash) and selling at bid `B` (rate `B`) is profitable iff `A < B`. -/
theorem venue_cycle {A B : K} (pos : 0 < A) : 1 < A⁻¹ * B ↔ A < B := by
  rw [← div_eq_inv_mul, one_lt_div pos]

end MarketMath.Arbitrage.Networks
