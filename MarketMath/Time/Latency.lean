import MarketMath.Core.Timed
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Basic

/-! # The latency race, quantitatively

An opportunity that needs standing quotes (a crossed market, `Core.crossed_book_arbitrage`)
pays only if they are still there when the agent's orders arrive. In time (`Core/Timed`,
`delivered_after_delay`), an order observed at `τ` arrives at `τ + delay`. So, for a window
that opens at `s` and closes at `s + d`, an agent that learns of it `o` after it opens and
whose legs take `ℓA` and `ℓB` captures it exactly when both legs arrive before it closes:

* `captures_iff`: capture ⇔ `o + max ℓA ℓB < d`;
* `captures_of_faster`: capture is monotone, a faster agent captures everything a slower
  one does;
* `capturedCount_antitone`, `capturedValue_antitone`: over a sample of crossings, the
  number and the value captured fall as latency rises. They are tail sums of the
  duration distribution;
* `not_captures_of_short`: no finite latency captures a crossing shorter than it, so a
  latency guarantees every crossing of a class only if that class is bounded below in
  duration;
* `race_lost`: against a competitor who observes no later and is strictly faster on a
  leg, that leg is taken first (`Core/Timed.faster_agent_first`). Capture is then an
  upper bound, reached only by the fastest agent;
* `delivered_within_window`: in a timed market history, a delivered action observed `lag`
  after the window opened arrives inside it iff `lag + delay < duration`, where `delay` is
  the agent's decision time (for machine agents, `TimedPopulation.machineDelay`).
-/

namespace MarketMath.Time.Latency

/-- A crossing that starts at `start` and lasts `duration` (nanoseconds). -/
structure Window where
  start : ℕ
  duration : ℕ
  /-- Net value of taking both sides, per the displayed size. -/
  value : ℕ := 0

/-- Arrival time of a leg sent by an agent with feed lag `lag` and leg delay `leg`. -/
def arrival (w : Window) (lag leg : ℕ) : ℕ := w.start + lag + leg

/-- Both legs arrive while the crossing still stands. -/
def Captures (w : Window) (lag legA legB : ℕ) : Prop :=
  arrival w lag legA < w.start + w.duration ∧ arrival w lag legB < w.start + w.duration

instance (w : Window) (lag legA legB : ℕ) : Decidable (Captures w lag legA legB) := by
  unfold Captures; infer_instance

/-- **Capture condition.** Feed lag plus the slower leg is shorter than the crossing. -/
theorem captures_iff (w : Window) (lag legA legB : ℕ) :
    Captures w lag legA legB ↔ lag + max legA legB < w.duration := by
  unfold Captures arrival
  constructor
  · rintro ⟨a, b⟩
    rcases le_total legA legB with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · intro h
    have ha := le_max_left legA legB
    have hb := le_max_right legA legB
    omega

/-- **Monotone in speed.** A faster agent captures every crossing a slower one does. -/
theorem captures_of_faster (w : Window) {lag lag' legA legA' legB legB' : ℕ}
    (hl : lag' ≤ lag) (ha : legA' ≤ legA) (hb : legB' ≤ legB)
    (slow : Captures w lag legA legB) : Captures w lag' legA' legB' := by
  rw [captures_iff] at *
  have := max_le_max ha hb
  omega

/-- **No latency beats a crossing shorter than it.** -/
theorem not_captures_of_short (w : Window) (lag legA legB : ℕ)
    (short : w.duration ≤ lag + max legA legB) : ¬ Captures w lag legA legB := by
  rw [captures_iff]; omega

/-- A latency `L` (feed lag plus slower leg) guarantees every crossing of a sample only
if every crossing in it lasts longer than `L`. -/
theorem captures_all_iff (ws : List Window) (lag legA legB : ℕ) :
    (∀ w ∈ ws, Captures w lag legA legB) ↔ ∀ w ∈ ws, lag + max legA legB < w.duration := by
  simp only [captures_iff]

/-- Number of crossings in a sample captured at total latency `L`. -/
def capturedCount (ws : List Window) (L : ℕ) : ℕ :=
  (ws.filter fun w => decide (L < w.duration)).length

/-- Value captured at total latency `L`. -/
def capturedValue (ws : List Window) (L : ℕ) : ℕ :=
  ((ws.filter fun w => decide (L < w.duration)).map Window.value).sum

theorem capturedCount_eq (ws : List Window) (lag legA legB : ℕ) :
    capturedCount ws (lag + max legA legB) =
      (ws.filter fun w => decide (Captures w lag legA legB)).length := by
  unfold capturedCount
  congr 1
  apply List.filter_congr
  intro w _
  simp only [captures_iff]

/-- **Captured count falls with latency.** -/
theorem capturedCount_antitone (ws : List Window) : Antitone (capturedCount ws) := by
  intro L L' h
  induction ws with
  | nil => simp [capturedCount]
  | cons w ws ih =>
      unfold capturedCount at *
      by_cases a : L' < w.duration
      · have b : L < w.duration := lt_of_le_of_lt h a
        simp only [List.filter_cons, a, b, decide_true, ite_true, List.length_cons]
        omega
      · by_cases b : L < w.duration
        · simp only [List.filter_cons, a, b, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false,
            List.length_cons]
          omega
        · simp only [List.filter_cons, a, b, decide_false]
          exact ih

/-- **Captured value falls with latency.** -/
theorem capturedValue_antitone (ws : List Window) : Antitone (capturedValue ws) := by
  intro L L' h
  induction ws with
  | nil => simp [capturedValue]
  | cons w ws ih =>
      unfold capturedValue at *
      by_cases a : L' < w.duration
      · have b : L < w.duration := lt_of_le_of_lt h a
        simp only [List.filter_cons, a, b, decide_true, ite_true, List.map_cons, List.sum_cons]
        omega
      · by_cases b : L < w.duration
        · simp only [List.filter_cons, a, b, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false,
            List.map_cons, List.sum_cons]
          omega
        · simp only [List.filter_cons, a, b, decide_false]
          exact ih

/-- At a latency at least as long as every crossing in the sample, nothing is captured. -/
theorem capturedCount_of_long (ws : List Window) (L : ℕ) (long : ∀ w ∈ ws, w.duration ≤ L) :
    capturedCount ws L = 0 := by
  unfold capturedCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro w mem
  have := long w mem
  simp only [decide_eq_true_eq, not_lt]
  exact this

/-- **The race.** If a competitor observes no later and is strictly faster on a leg, its
order on that leg arrives first, and the quote it takes is gone when the agent's leg
arrives: the agent cannot be guaranteed that leg. -/
theorem race_lost (w : Window) {lag leg lagC legC : ℕ} (observes : lagC ≤ lag)
    (faster : legC < leg) : arrival w lagC legC < arrival w lag leg := by
  unfold arrival; omega

/-- **Timed histories.** In a timed market history (`Core/Timed`), a delivered action that
was observed `lag` after a window opened reaches the venue inside the window iff its
observation lag plus its decision time is shorter than the window. -/
theorem delivered_within_window {Id Holder Asset K Agent Signal : Type*} [DecidableEq Id]
    [DecidableEq Asset] [CommRing K] [PartialOrder K] [DecidableEq Agent]
    (pop : MarketMath.Core.TimedPopulation Id Holder Asset K Agent Signal)
    (venue : MarketMath.Core.Venue Id Holder Asset K)
    {before after : MarketMath.Core.TimedPopulation.Config Id Holder Asset K Agent Signal} {index : ℕ}
    (step : (pop.system venue).step before (.deliver index) () after)
    {item : MarketMath.Core.TimedPopulation.InFlight Agent (MarketMath.Core.Event Id Holder Asset K)}
    (found : before.inFlight[index]? = some item) (w : Window) (lag : ℕ)
    (observed : item.observedAt = w.start + lag) :
    before.now < w.start + w.duration ↔ lag + item.delay < w.duration := by
  obtain ⟨item', found', now⟩ := MarketMath.Core.TimedPopulation.delivered_after_delay pop venue step
  rw [found] at found'
  cases found'
  rw [now, observed]
  omega

end MarketMath.Time.Latency
