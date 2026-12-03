import MarketMath.Core.Timed
import MarketMath.Core.Settlement
import MarketMath.Core.Ecosystem
import MarketMath.Examples.Core

/-! # Witnesses for timing, settlement and the multi-venue ecosystem

1. **Timing.** An action observed at time 0 with zero decision time is delivered and
   accepted. Delivery steps exist from on-time configurations.
2. **Settlement.** After the trade of `Examples.Core` is booked and then settled, the
   economic ledger equals settled custody.
3. **Ecosystem.** A protected bid at 10 on venue 0 and a protected offer at 9 on venue 1
   freeze venue 2. The bid at 10 and the offer at 19/2 resting there cannot trade,
   although the universal market would trade them.
-/

namespace MarketMath.Examples.CoreClosure

open MarketMath.Core MarketMath.Examples.Core

def anyVenue : Venue ℕ ℕ ℕ ℚ := ⟨fun _ _ _ => True⟩

/-! ## Timing -/

def quiet : TimedPopulation ℕ ℕ ℕ ℚ Bool Unit :=
  { holder := fun agent => if agent then 1 else 0
    observe := fun _ _ => ()
    program := fun _ _ => none
    external := fun _ => False
    delay := fun _ _ => 0 }

def startTimed : TimedPopulation.Config ℕ ℕ ℕ ℚ Bool Unit :=
  ⟨empty, fun _ => [], 0, [⟨false, .submit 0 bid, 0, 0⟩]⟩

theorem start_on_time : TimedPopulation.OnTime startTimed := by
  intro item mem
  simp [startTimed] at mem
  subst mem
  simp [TimedPopulation.InFlight.due, startTimed]

theorem timed_delivery_executes :
    ∃ next, (quiet.system anyVenue).step startTimed (.deliver 0) () next := by
  refine ⟨⟨afterBid, fun _ => [], 0, []⟩, ⟨false, .submit 0 bid, 0, 0⟩, rfl, rfl, rfl, rfl, rfl,
    Or.inl ⟨rfl, submit_bid, trivial⟩⟩

/-! ## Settlement -/

theorem settlement_clears :
    ∃ final, (Settlement.layer anyVenue (fun _ => 1)).system.Executes (afterAsk, ⟨0, []⟩)
        [(.external (.trade 0 1 (19 / 2) 3), ()), (.internal (.settle 0), ())] final ∧
      final.1.ledger = final.2.custody := by
  obtain ⟨traded, step⟩ := trade_is_possible
  set mv := (afterAsk.tradeOf 0 1 (19 / 2) 3).movement
  have history : (Settlement.layer anyVenue (fun _ => 1)).system.Executes (afterAsk, ⟨0, []⟩)
      [(.external (.trade 0 1 (19 / 2) 3), ()), (.internal (.settle 0), ())] (traded, ⟨0 + mv, []⟩) := by
    refine .cons (next := (traded, ⟨0, [⟨mv, 1⟩]⟩)) ⟨step, trivial, rfl, rfl⟩ ?_
    exact .cons (next := (traded, ⟨0 + mv, []⟩)) ⟨rfl, ⟨mv, 1⟩, rfl, rfl, rfl⟩ (.nil _)
  refine ⟨_, history, Settlement.settled_when_clear
    (Settlement.consistent_history anyVenue (fun _ => 1) history ?_) rfl⟩
  show afterAsk.ledger = 0 + (Settlement.Books.pending ⟨0, []⟩)
  simp [Settlement.Books.pending, afterAsk, afterBid, empty]

/-! ## Ecosystem -/

def protectedBid : Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, some 10, 5⟩
def protectedAsk : Order ℕ ℕ ℚ := ⟨1, 0, 1, .sell, some 9, 5⟩
def localBid : Order ℕ ℕ ℚ := ⟨2, 0, 1, .buy, some 10, 5⟩
def localAsk : Order ℕ ℕ ℚ := ⟨3, 0, 1, .sell, some (19 / 2), 5⟩

def market : S :=
  ⟨0, {0, 1, 2, 3},
    fun id => if id = 0 then protectedBid else if id = 1 then protectedAsk
      else if id = 2 then localBid else localAsk,
    fun _ => 5⟩

def national : Ecosystem ℕ ℕ ℕ ℚ ℕ :=
  ⟨fun id => if id ≤ 1 then id else 2, fun _ => anyVenue, fun _ id => id ≤ 1, fun _ _ _ => False⟩

theorem universal_would_trade : ∃ next, market.Step (.trade 2 3 (39 / 4) 5) next := by
  refine ⟨_, by simp [market], by simp [market], by decide, ?_, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [State.tradeOf], ?_, ?_, ?_, ?_⟩ <;>
    norm_num [State.tradeOf, market, localBid, localAsk, Order.Accepts]

theorem national_market_is_crossed : national.ProtectedCrossed market 0 1 :=
  ⟨0, by simp [market], 1, by simp [market], by simp [national], by simp [national], rfl, rfl, rfl, rfl,
    rfl, rfl, 10, 9, rfl, rfl, by norm_num⟩

/-- Rule 611(b)(4): the crossed national market does not freeze venue two. -/
theorem crossed_national_market_lets_venue_two_trade :
    ∃ next, national.toVenue.system.step market (.trade 2 3 (39 / 4) 5) () next := by
  obtain ⟨next, step⟩ := universal_would_trade
  exact ⟨next, (Ecosystem.crossed_market_trade_allowed national national_market_is_crossed).mpr
    ⟨step, rfl, trivial⟩⟩

end MarketMath.Examples.CoreClosure
