import MarketMath.Markets.US.Nasdaq.Equity4.CoreRouting
import Mathlib.Tactic.NormNum

/-! # Witness: a routed lot fills away

Order `0` is a five-share buy whose lot has been sent to an away center. Order `1` is a
three-share sell resting at that center. The universal trade of three shares is a step
of the routing venue. Afterwards the lot has two shares remaining and three executed
away, and the coupling invariant holds before and after. The routing theorems
therefore have models.
-/

namespace MarketMath.Examples.NasdaqRouting

open MarketMath.Core MarketMath.Nasdaq.Equity4 MarketMath.Nasdaq.Equity4.CoreRouting

abbrev S := State ℕ ℕ ℕ ℚ

def child : Core.Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, some 10, 5⟩
def awayAsk : Core.Order ℕ ℕ ℚ := ⟨1, 0, 1, .sell, some 9, 3⟩

def routed : S :=
  ⟨0, {0, 1}, fun id => if id = 0 then child else awayAsk, fun id => if id = 0 then 5 else 3⟩

def lotsBefore : Lots ℕ Unit ℕ := fun id => if id = 0 then some ⟨.away (), 5, 0, 0, 0⟩ else none
def lotsAfter : Lots ℕ Unit ℕ := fun id => if id = 0 then some ⟨.away (), 2, 3, 0, 0⟩ else none

def env : Environment ℕ ℕ ℕ Unit := ⟨fun _ => .scan, fun _ id => if id = 1 then some () else none⟩

def anyVenue : Venue ℕ ℕ ℕ ℚ := ⟨fun _ _ _ => True⟩

theorem routed_coupled : Coupled (routed, lotsBefore) := by
  intro id lot seen _
  by_cases zero : id = 0
  · subst zero
    simp only [lotsBefore, ite_true, Option.some.injEq] at seen
    subst seen
    constructor
    · intro _; norm_num [routed]
    · intro dead; exact absurd (by simp [routed]) dead
  · simp [lotsBefore, zero] at seen

theorem away_fill_step :
    ∃ next, (venue (Time := ℕ) anyVenue env).system.step (routed, lotsBefore)
      (.external (.trade 0 1 (19 / 2) 3)) () (next, lotsAfter) := by
  refine ⟨_, ⟨by simp [routed], by simp [routed], by decide, ?_, rfl⟩, trivial, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [State.tradeOf], ?_, ?_, ?_, ?_⟩ <;>
      norm_num [State.tradeOf, routed, child, awayAsk, Core.Order.Accepts]
  · simp only [LegRule, lotsBefore, ite_true, isTerminal]
    refine ⟨(), 3, by norm_num, by simp [env], ⟨.away (), 2, 3, 0, 0⟩, by simp [lotsAfter], rfl,
      by norm_num, by norm_num, rfl⟩
  · simp [LegRule, lotsBefore, lotsAfter]
  · intro id notLeg
    have ne0 : id ≠ 0 := fun same => notLeg (by simp [same])
    simp [lotsBefore, lotsAfter, ne0]

theorem away_fill_keeps_coupling :
    ∃ next : S, Coupled (next, lotsAfter) ∧
      ∀ lot, lotsAfter 0 = some lot → lot.remaining + lot.executedAway = 5 := by
  obtain ⟨next, step⟩ := away_fill_step
  refine ⟨next, coupled_step anyVenue env step routed_coupled, ?_⟩
  intro lot seen
  simp only [lotsAfter, ite_true, Option.some.injEq] at seen
  subst seen
  rfl

end MarketMath.Examples.NasdaqRouting
