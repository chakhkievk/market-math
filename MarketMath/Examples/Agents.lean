import MarketMath.Core.Agents
import MarketMath.Examples.Core

/-! # Witness: a trade produced by two agent programs

Agent `false` acts for holder `0`. On its first wake it bids for five shares at 10.
Agent `true` acts for holder `1`. On its first wake it offers three shares at 9. Under
the schedule "wake buyer, wake seller, engine trade at 19/2 for 3", the population
produces a market history. That history is a venue history, and by `history_determined`
it is the only one this schedule can produce. The traded price and positions are
consequences of the two programs and the schedule.
-/

namespace MarketMath.Examples.Agents

open MarketMath.Core MarketMath.Examples.Core

def twoTraders : Population ℕ ℕ ℕ ℚ Bool Unit where
  holder agent := if agent then 1 else 0
  observe _ _ := ()
  program agent history :=
    if history.length = 1 then some (if agent then .submit 1 ask else .submit 0 bid) else none
  external _ := False

def anyVenue : Venue ℕ ℕ ℕ ℚ := ⟨fun _ _ _ => True⟩

def start : S × Population.Memory Bool Unit := (empty, fun _ => [])

def schedule : List (Population.Move Bool (Event ℕ ℕ ℕ ℚ) × Unit) :=
  [(.wake false, ()), (.wake true, ()), (.engine (.trade 0 1 (19 / 2) 3), ())]

theorem agents_produce_a_trade :
    ∃ final, (twoTraders.system anyVenue).Executes start schedule final := by
  obtain ⟨traded, tradeStep⟩ := trade_is_possible
  let m₁ : Population.Memory Bool Unit := Function.update (fun _ => []) false [()]
  let m₂ : Population.Memory Bool Unit := Function.update m₁ true [()]
  refine ⟨(traded, m₂), .cons (next := (afterBid, m₁)) ?_ (.cons (next := (afterAsk, m₂)) ?_
    (.cons (next := (traded, m₂)) ?_ (.nil _)))⟩
  · show _ ∧ _
    refine ⟨rfl, ?_⟩
    simp only [twoTraders, start, List.length_singleton, Bool.false_eq_true, ↓reduceIte]
    exact Or.inl ⟨rfl, submit_bid, trivial⟩
  · show _ ∧ _
    refine ⟨by simp [m₁, m₂], ?_⟩
    have fresh : m₁ true = [] := by simp [m₁]
    simp only [twoTraders, fresh, List.length_singleton, ↓reduceIte]
    exact Or.inl ⟨rfl, submit_ask, trivial⟩
  · exact ⟨rfl, trivial, tradeStep, trivial⟩

theorem agents_trade_is_unique {first second : S × Population.Memory Bool Unit}
    (h₁ : (twoTraders.system anyVenue).Executes start schedule first)
    (h₂ : (twoTraders.system anyVenue).Executes start schedule second) : first = second :=
  Population.history_determined twoTraders anyVenue h₁ h₂

end MarketMath.Examples.Agents
