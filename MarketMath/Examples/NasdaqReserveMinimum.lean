import MarketMath.Markets.US.Nasdaq.Equity4.CoreReserve
import MarketMath.Markets.US.Nasdaq.Equity4.CoreMinimumQuantity
import Mathlib.Tactic.NormNum

/-! # Witnesses for reserve orders and Minimum Quantity

1. A reserve order with three hidden and two displayed shares is submitted on the
   reserve venue. The resulting paired state is consistent, so the reserve invariant
   has a nonempty model.
2. A crossing bid (5 shares at 10) and a resting offer (100 shares at 9 with a
   50-share minimum) trade in the universal market, but no trade is possible on the
   Minimum Quantity venue. Crossed books can persist because of a venue attribute alone.
-/

namespace MarketMath.Examples.NasdaqReserveMinimum

open MarketMath.Core MarketMath.Nasdaq.Equity4 MarketMath.Nasdaq.Equity4.CoreRefinement

abbrev Oid := fun _ : Unit => ℕ
abbrev Ids := Sigma Oid
abbrev S := State Ids ℕ ℕ ℚ

def trivialBase : Venue Ids ℕ ℕ ℚ := ⟨fun _ _ _ => True⟩

/-! ## Reserve -/

def reserveOrder : Core.Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, some 10, 5⟩

def pieces : Reserve.Pieces := ⟨⟨3, 10, 1⟩, [⟨7, 2, 10, 10, 1⟩]⟩

def emptyState : S := ⟨0, ∅, fun _ => reserveOrder, fun _ => 0⟩

def postedState : S :=
  { emptyState with live := {⟨(), 0⟩},
                    order := Function.update emptyState.order ⟨(), 0⟩ reserveOrder,
                    remaining := Function.update emptyState.remaining ⟨(), 0⟩ 5 }

def emptyLedger : CoreReserve.Ledger Oid := fun _ _ => none
def postedLedger : CoreReserve.Ledger Oid := fun _ o => if o = 0 then some (Reserve.State.opened pieces) else none

theorem reserve_submission_is_consistent
    (evidence : S → Reserve.ExecutionEvidence Oid) :
    (CoreReserve.venue trivialBase evidence).system.step (emptyState, emptyLedger)
        (.external (.submit ⟨(), 0⟩ reserveOrder)) () (postedState, postedLedger) ∧
      CoreReserve.Consistent (postedState, postedLedger) := by
  have step : (CoreReserve.venue trivialBase evidence).system.step (emptyState, emptyLedger)
      (.external (.submit ⟨(), 0⟩ reserveOrder)) () (postedState, postedLedger) := by
    refine ⟨⟨by simp [emptyState], by norm_num [reserveOrder], rfl⟩, trivial, ?_, ?_⟩
    · right
      refine ⟨Reserve.State.opened pieces, by simp [postedLedger], ?_⟩
      norm_num [Reserve.State.opened, pieces, Reserve.Pieces.total, Reserve.Pieces.shownShares,
        reserveOrder]
    · intro id notMem
      obtain ⟨⟨⟩, o⟩ := id
      have : o ≠ 0 := fun same => notMem (by simp [same])
      simp [postedLedger, emptyLedger, this]
  refine ⟨step, CoreReserve.reserve_pieces_match_remaining trivialBase evidence
    (.cons step (.nil _)) ?_⟩
  intro id reserve seen
  simp [emptyLedger] at seen

/-! ## Minimum Quantity -/

def smallBid : Core.Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, some 10, 5⟩
def bigAsk : Core.Order ℕ ℕ ℚ := ⟨1, 0, 1, .sell, some 9, 100⟩

def crossed : S :=
  ⟨0, {⟨(), 0⟩, ⟨(), 1⟩}, fun id => if id.2 = 0 then smallBid else bigAsk,
    fun id => if id.2 = 0 then 5 else 100⟩

def minimumEnv : CoreMinimumQuantity.Environment Oid ℕ ℕ :=
  ⟨fun _ _ o => if o = 1 then some 50 else none, fun _ id => id = ⟨(), 1⟩⟩

theorem crossed_book_trades_universally : ¬ crossed.Quiescent := by
  intro quiet
  apply quiet ⟨(), 0⟩ ⟨(), 1⟩ (19 / 2) 5 _
  refine ⟨by simp [crossed], by simp [crossed], by decide, ?_, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [State.tradeOf], ?_, ?_, ?_, ?_⟩ <;>
    norm_num [State.tradeOf, crossed, smallBid, bigAsk, Core.Order.Accepts]

theorem minimum_keeps_crossed_book_quiescent (buyer seller : Ids) (price quantity : ℚ) (next : S) :
    ¬ (CoreMinimumQuantity.venue trivialBase minimumEnv).system.step crossed
      (.trade buyer seller price quantity) () next := by
  intro step
  have core := step.1
  obtain ⟨buyerLive, sellerLive, _, ⟨⟨buys, sells, _, _⟩, _⟩, _⟩ := core
  have hb : buyer = ⟨(), 0⟩ := by
    have : buyer = ⟨(), 0⟩ ∨ buyer = ⟨(), 1⟩ := by simpa [crossed] using buyerLive
    rcases this with h | h
    · exact h
    · subst h; simp [State.tradeOf, crossed, bigAsk] at buys
  have hs : seller = ⟨(), 1⟩ := by
    have : seller = ⟨(), 0⟩ ∨ seller = ⟨(), 1⟩ := by simpa [crossed] using sellerLive
    rcases this with h | h
    · subst h; simp [State.tradeOf, crossed, smallBid] at sells
    · exact h
  subst hb hs
  exact (CoreMinimumQuantity.minimum_blocks_small_incoming (base := trivialBase) (env := minimumEnv)
    (before := crossed) (after := next) (security := ()) (resting := (1 : ℕ)) (incoming := (0 : ℕ))
    (minimum := 50) (price := price) (quantity := quantity) rfl rfl
    (by norm_num [crossed, CoreMinimumQuantity.effectiveMinimum])).1 step

end MarketMath.Examples.NasdaqReserveMinimum
