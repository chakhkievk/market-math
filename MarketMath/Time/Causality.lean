import MarketMath.Core.Timed
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Causality: latency is physics plus computation

`Latency` treats an agent's delay as a parameter. Here it is derived. Venues sit at sites
of a metric space (their data centres), and no signal travels faster than `c`. An agent
is a machine at some site that, after it receives information, runs for some number of
steps of some length before its order leaves. Its program is arbitrary: any Turing
machine, or any other computable agent, is one of these with `steps` its running time on
that input. So the bounds hold for every program.

* `light_cone`: an order that reacts to an event at site `x` reaches venue `v` no earlier
  than `t + dist x v / c`, **wherever the agent sits**. The proof is the triangle
  inequality: going through the agent's site is never shorter;
* `machine_latency`: a machine adds its computing time `steps · cycle` on top;
* `out_of_reach`: a quote at `v` that is gone within `dist x v / c` of the event cannot be
  hit by any agent, however fast its hardware or clever its program;
* `bump_out_of_reach`: an inbound delay at the venue (IEX's speed bump) adds to the bound;
* `hedged_profit`, `single_leg_loss`, `legging_no_guarantee`: when both legs of a crossing
  fill, the profit is at least the displayed edge. When one leg fills alone, the result
  depends on the later unwind price and can be any loss.

* `timed_out_of_reach`: the same bound for an agent of a timed population (`Core/Timed`),
  whose computing time is its decision delay on the history it observed. With
  `TimedPopulation.ofMachines` that delay is a Turing machine's step bound.

For the US equity venues the sites are three data centres: Mahwah (NYSE group), Carteret
(Nasdaq group) and Secaucus (Cboe, IEX, MEMX, MIAX). Light needs about 87 µs between
Carteret and Secaucus, 117 µs between Mahwah and Secaucus and 191 µs between Mahwah and
Carteret, so no agent reacts across those pairs faster.
-/

namespace MarketMath.Time.Causality

variable {P : Type*} [PseudoMetricSpace P]

/-- **The light cone.** An agent at site `p` hears of an event at site `x` (time `t`) at
`recv`, sends its order at `emit`, and the order reaches venue `v` at `arr`. If no signal is
faster than `c`, then `arr ≥ t + dist x v / c`, for every site `p`. -/
theorem light_cone {c : ℝ} (hc : 0 < c) (x p v : P) {t recv emit arr : ℝ}
    (hrecv : t + dist x p / c ≤ recv) (hemit : recv ≤ emit) (harr : emit + dist p v / c ≤ arr) :
    t + dist x v / c ≤ arr := by
  have tri : dist x v / c ≤ dist x p / c + dist p v / c := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle x p v) hc.le
  linarith

/-- An agent: where it runs, how many steps its program takes on the input that matters,
and how long each step takes. -/
structure Machine (P : Type*) where
  site : P
  steps : ℕ
  cycle : ℝ

/-- **Machines add their computing time.** -/
theorem machine_latency {c : ℝ} (hc : 0 < c) (M : Machine P) (x v : P) {t recv arr : ℝ}
    (hrecv : t + dist x M.site / c ≤ recv)
    (harr : recv + M.steps * M.cycle + dist M.site v / c ≤ arr) :
    t + dist x v / c + M.steps * M.cycle ≤ arr := by
  have tri : dist x v / c ≤ dist x M.site / c + dist M.site v / c := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle x M.site v) hc.le
  linarith

/-- **Out of reach.** A quote at venue `v` that stands only until `t + d`, with `d` no longer
than light needs from the triggering venue, is never hit by an order reacting to the
trigger, whatever the agent's site, hardware or program. -/
theorem out_of_reach {c : ℝ} (hc : 0 < c) (M : Machine P) (hcyc : 0 ≤ M.cycle) (x v : P)
    {t d recv arr : ℝ} (hd : d ≤ dist x v / c)
    (hrecv : t + dist x M.site / c ≤ recv)
    (harr : recv + M.steps * M.cycle + dist M.site v / c ≤ arr) :
    ¬ arr < t + d := by
  have := machine_latency hc M x v hrecv harr
  have : 0 ≤ (M.steps : ℝ) * M.cycle := mul_nonneg (Nat.cast_nonneg _) hcyc
  intro h
  linarith

/-- **Speed bumps.** If the venue holds each inbound order for `bump` before it can trade,
the order trades no earlier than `t + dist x v / c + bump`. -/
theorem bump_out_of_reach {c : ℝ} (hc : 0 < c) (x p v : P) {t recv emit arr bump d : ℝ}
    (hrecv : t + dist x p / c ≤ recv) (hemit : recv ≤ emit) (harr : emit + dist p v / c ≤ arr)
    (hd : d ≤ dist x v / c + bump) : ¬ arr + bump < t + d := by
  have := light_cone hc x p v hrecv hemit harr
  intro h
  linarith

/-- **Both legs filled.** Buying `q` at `a ≤ A` and selling `q` at `b ≥ B`, with fee `f` per
share per leg, earns at least the displayed edge `(B - A - 2f) q`. -/
theorem hedged_profit {q a b A B f : ℝ} (hq : 0 ≤ q) (ha : a ≤ A) (hb : B ≤ b) :
    (B - A - 2 * f) * q ≤ (b - a - 2 * f) * q :=
  mul_le_mul_of_nonneg_right (by linarith) hq

/-- **One leg filled.** Bought `q` at `a`, unwound at `u`: a loss exactly when the unwind
price is below `a + 2f`. -/
theorem single_leg_loss {q a u f : ℝ} (hq : 0 < q) :
    (u - a - 2 * f) * q < 0 ↔ u < a + 2 * f := by
  constructor
  · intro h
    by_contra hu
    have : 0 ≤ (u - a - 2 * f) * q := mul_nonneg (by linarith) hq.le
    linarith
  · intro hu
    exact mul_neg_of_neg_of_pos (by linarith) hq

/-- **Legging carries no guarantee.** For every fill price there is an unwind price, and so
a market path, that turns a single filled leg into a loss of any size. -/
theorem legging_no_guarantee (q a f loss : ℝ) :
    ∃ u, (u - a - 2 * f) * q ≤ -loss * q := by
  refine ⟨a + 2 * f - loss, ?_⟩
  ring_nf
  exact le_refl _

/-- A timed agent placed at `site`: its computing steps on `history` are its decision
delay there, each lasting `cycle`. -/
def Machine.ofTimed {Id Holder Asset K Agent Signal : Type*} [AddCommGroup K]
    (pop : MarketMath.Core.TimedPopulation Id Holder Asset K Agent Signal) (agent : Agent)
    (history : List Signal) (site : P) (cycle : ℝ) : Machine P :=
  ⟨site, pop.delay agent history, cycle⟩

/-- **Timed agents cannot beat light.** Whatever its program, an agent of a timed population
cannot hit a quote that is gone within light time of the event that triggered it. -/
theorem timed_out_of_reach {Id Holder Asset K Agent Signal : Type*} [AddCommGroup K]
    (pop : MarketMath.Core.TimedPopulation Id Holder Asset K Agent Signal) (agent : Agent)
    (history : List Signal) {c : ℝ} (hc : 0 < c) (site : P) {cycle : ℝ} (hcyc : 0 ≤ cycle)
    (x v : P) {t d recv arr : ℝ} (hd : d ≤ dist x v / c)
    (hrecv : t + dist x site / c ≤ recv)
    (harr : recv + (pop.delay agent history : ℝ) * cycle + dist site v / c ≤ arr) :
    ¬ arr < t + d :=
  out_of_reach hc (Machine.ofTimed pop agent history site cycle) hcyc x v hd hrecv harr

end MarketMath.Time.Causality
