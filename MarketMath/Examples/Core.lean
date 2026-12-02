import MarketMath.Core.Market
import MarketMath.Core.Auction
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! # Consistency witnesses for the universal market

These examples show that the hypotheses of the core theorems are satisfiable, so none
of them holds vacuously. Holders, assets and identifiers are natural numbers. Asset `0`
is a share and asset `1` is cash. Prices and quantities are exact rationals.
-/

namespace MarketMath.Examples.Core

open MarketMath.Core

abbrev S := State ℕ ℕ ℕ ℚ

def placeholder : Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, none, 0⟩

def bid : Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, some 10, 5⟩
def ask : Order ℕ ℕ ℚ := ⟨1, 0, 1, .sell, some 9, 3⟩

def empty : S := ⟨0, ∅, fun _ => placeholder, fun _ => 0⟩

def afterBid : S :=
  { empty with live := {0}, order := Function.update empty.order 0 bid,
               remaining := Function.update empty.remaining 0 5 }

def afterAsk : S :=
  { afterBid with live := insert 1 afterBid.live,
                  order := Function.update afterBid.order 1 ask,
                  remaining := Function.update afterBid.remaining 1 3 }

theorem submit_bid : empty.Step (.submit 0 bid) afterBid :=
  ⟨by simp [empty], by norm_num [bid], rfl⟩

theorem submit_ask : afterBid.Step (.submit 1 ask) afterAsk :=
  ⟨by simp [afterBid], by norm_num [ask], rfl⟩

/-- The two orders cross (bid 10, offer 9), so the universal market admits a trade of
three shares at the rational price 19/2, strictly inside both limits. -/
theorem trade_is_possible :
    ∃ next, afterAsk.Step (.trade 0 1 (19 / 2) 3) next := by
  refine ⟨_, by simp [afterAsk, afterBid], by simp [afterAsk, afterBid], by decide, ?_, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [State.tradeOf], ?_, ?_, ?_, ?_⟩ <;>
    norm_num [State.tradeOf, afterAsk, afterBid, empty, Function.update, bid, ask,
      Order.Accepts]

/-- A state is not quiescent when its active bid and offer cross. -/
theorem crossed_state_not_quiescent : ¬ afterAsk.Quiescent := by
  intro quiet
  obtain ⟨next, step⟩ := trade_is_possible
  exact quiet 0 1 (19 / 2) 3 next step

def lowBid : Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, some 9, 5⟩
def highAsk : Order ℕ ℕ ℚ := ⟨1, 0, 1, .sell, some 10, 3⟩

def separated : S :=
  ⟨0, {0, 1}, fun id => if id = 0 then lowBid else highAsk, fun _ => 1⟩

/-- A book with bid 9 and offer 10 is quiescent, so `quiescent_spread` has a model. -/
theorem separated_quiescent : separated.Quiescent := by
  rw [State.quiescent_iff]
  intro buyer seller activeBuyer activeSeller _ opposes crosses
  have buyerMem : buyer = 0 ∨ buyer = 1 := by simpa [separated] using activeBuyer.1
  have sellerMem : seller = 0 ∨ seller = 1 := by simpa [separated] using activeSeller.1
  rcases buyerMem with rfl | rfl <;> rcases sellerMem with rfl | rfl <;>
    simp_all [separated, Order.Opposes, Order.Crosses, lowBid, highAsk]
  norm_num at crosses

/-- A two-buyer, two-seller call auction. Volume is maximal at a submitted sell limit. -/
def call : CallBook ℕ ℚ :=
  ⟨{0, 1}, {2, 3},
    fun i => if i = 0 then 10 else if i = 1 then 8 else if i = 2 then 7 else 9, fun _ => 1⟩

theorem call_wellFormed : call.WellFormed := fun _ => by norm_num [call]

theorem call_has_volume_maximiser :
    ∃ order ∈ call.sells, ∀ price, call.volume price ≤ call.volume (call.limit order) :=
  CallBook.volume_max_at_sell_limit call_wellFormed ⟨2, by simp [call]⟩

end MarketMath.Examples.Core
