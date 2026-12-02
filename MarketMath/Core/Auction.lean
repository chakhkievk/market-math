import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Defs

/-! # Call auctions: supply and demand as derived objects

A call auction collects a finite set of limit orders and executes them at one price.
Supply and demand curves are not primitives here. They are *defined* from the submitted
orders, and their shape is *proved*:

* demand at a price is the buy quantity willing to pay at least that price, and is
  antitone (`demand_antitone`);
* offered supply at a price is the sell quantity willing to accept at most that price,
  and is monotone (`offer_monotone`);
* executable volume at a price is the smaller of the two;
* if any sell order exists, executable volume attains its global maximum at some
  submitted sell limit price (`volume_max_at_sell_limit`). The maximisation over a
  possibly infinite, dense price set reduces exactly to a finite one.

The theorem does not choose among several volume-maximising prices. Venue rules add
tie-breaking (imbalance, reference price, etc.) as further restrictions.
-/

namespace MarketMath.Core

universe i k

structure CallBook (ι : Type i) (K : Type k) where
  buys : Finset ι
  sells : Finset ι
  limit : ι → K
  quantity : ι → K

namespace CallBook

variable {ι : Type i} {K : Type k} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Quantity bid at or above `price`. -/
def demand (book : CallBook ι K) (price : K) : K :=
  ∑ order ∈ book.buys.filter (fun order => price ≤ book.limit order), book.quantity order

/-- Quantity offered at or below `price`. -/
def offer (book : CallBook ι K) (price : K) : K :=
  ∑ order ∈ book.sells.filter (fun order => book.limit order ≤ price), book.quantity order

/-- Quantity that can execute at a single price `price`. -/
def volume (book : CallBook ι K) (price : K) : K :=
  min (book.demand price) (book.offer price)

/-- Submitted quantities are nonnegative. -/
def WellFormed (book : CallBook ι K) : Prop :=
  ∀ order, 0 ≤ book.quantity order

variable {book : CallBook ι K}

theorem demand_antitone (wf : book.WellFormed) : Antitone book.demand := by
  intro low high le
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro order mem
    simp only [Finset.mem_filter] at mem ⊢
    exact ⟨mem.1, le_trans le mem.2⟩
  · intro order _ _
    exact wf order

theorem offer_monotone (wf : book.WellFormed) : Monotone book.offer := by
  intro low high le
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro order mem
    simp only [Finset.mem_filter] at mem ⊢
    exact ⟨mem.1, le_trans mem.2 le⟩
  · intro order _ _
    exact wf order

theorem volume_nonneg (wf : book.WellFormed) (price : K) : 0 ≤ book.volume price :=
  le_min (Finset.sum_nonneg fun order _ => wf order)
    (Finset.sum_nonneg fun order _ => wf order)

/-- Lowering the price to the highest sell limit not above it keeps the offered set and
can only increase demand. -/
theorem volume_le_at_sell_limit (wf : book.WellFormed) (price : K) :
    book.volume price ≤ 0 ∨
      ∃ order ∈ book.sells, book.volume price ≤ book.volume (book.limit order) := by
  set eligible := book.sells.filter (fun order => book.limit order ≤ price) with heligible
  rcases eligible.eq_empty_or_nonempty with empty | nonempty
  · left
    have zero : book.offer price = 0 := by
      simp only [offer, ← heligible, empty, Finset.sum_empty]
    exact (min_le_right _ _).trans zero.le
  · right
    obtain ⟨best, bestMem, bestMax⟩ := eligible.exists_max_image book.limit nonempty
    have bestFacts := Finset.mem_filter.mp bestMem
    refine ⟨best, bestFacts.1, ?_⟩
    have sameOffer : book.offer (book.limit best) = book.offer price := by
      unfold offer
      congr 1
      ext order
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨mem, le⟩
        exact ⟨mem, le_trans le bestFacts.2⟩
      · rintro ⟨mem, le⟩
        exact ⟨mem, bestMax order (Finset.mem_filter.mpr ⟨mem, le⟩)⟩
    unfold volume
    rw [sameOffer]
    exact min_le_min_right _ (demand_antitone wf bestFacts.2)

/-- If any sell order is present, some submitted sell limit maximises executable
volume over all prices in `K`. -/
theorem volume_max_at_sell_limit (wf : book.WellFormed) (nonempty : book.sells.Nonempty) :
    ∃ order ∈ book.sells, ∀ price, book.volume price ≤ book.volume (book.limit order) := by
  obtain ⟨best, bestMem, bestMax⟩ :=
    book.sells.exists_max_image (fun order => book.volume (book.limit order)) nonempty
  refine ⟨best, bestMem, fun price => ?_⟩
  rcases volume_le_at_sell_limit wf price with nonpos | ⟨order, mem, le⟩
  · exact nonpos.trans (volume_nonneg wf _)
  · exact le.trans (bestMax order mem)

end CallBook
end MarketMath.Core
