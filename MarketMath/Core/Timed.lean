import MarketMath.Core.Agents
import MarketMath.Core.StatefulVenue

/-! # Timed agents: computation takes market time

An agent that wakes at time `τ` observes the market, runs its program, and its action
reaches the venue only at `τ + delay`, where `delay` is the agent's decision time on
that observation history. Meanwhile other agents act and the venue trades. The action
is judged against the market as it is on arrival, not as it was observed: stale actions
can be rejected.

Configurations hold the universal state, the agents' memories, the current time and
the queue of actions in flight. Moves are: an agent wakes, a due action is delivered,
the engine trades, or the clock ticks. The clock may tick only when nothing in flight
is due now.

Proved:

* `inFlight_not_overdue`: nothing in flight is ever overdue;
* `delivered_after_delay`: an action is delivered exactly `delay` ticks after its
  observation;
* `faster_wins`: when an action is delivered, no action with an earlier due time is
  still in flight. If two agents observe at the same time, the one with the shorter
  decision time reaches the market first;
* `timed_history_is_venue_history`: every timed history is a venue history, so all
  universal theorems hold;
* `machineDelay`, `faster_machine_wins`: with decision times given by Mathlib Turing
  machines (`TM2ComputableInTime`), the agent whose machine finishes in fewer steps
  reaches the market first. Computational complexity is a market advantage.
-/

namespace MarketMath.Core

universe d h a k x y

/-- A population whose decisions take time. -/
structure TimedPopulation (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k)
    [AddCommGroup K] (Agent : Type x) (Signal : Type y)
    extends Population Id Holder Asset K Agent Signal where
  /-- Decision time, in ticks, of an agent on an observation history. -/
  delay : Agent → List Signal → ℕ

namespace TimedPopulation

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k} {Agent : Type x}
variable {Signal : Type y}

/-- An action in flight. -/
structure InFlight (Agent : Type x) (Event : Type*) where
  agent : Agent
  event : Event
  observedAt : ℕ
  delay : ℕ

def InFlight.due {Agent : Type x} {Event : Type*} (item : InFlight Agent Event) : ℕ :=
  item.observedAt + item.delay

structure Config (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k) [AddCommGroup K]
    (Agent : Type x) (Signal : Type y) where
  state : State Id Holder Asset K
  memory : Population.Memory Agent Signal
  now : ℕ
  inFlight : List (InFlight Agent (Event Id Holder Asset K))

inductive Move (Agent : Type x) (Event : Type*)
  | wake (agent : Agent)
  | deliver (index : ℕ)
  | engine (event : Event)
  | tick

variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K] [DecidableEq Agent]

/-- The timed market. -/
def system (pop : TimedPopulation Id Holder Asset K Agent Signal) (venue : Venue Id Holder Asset K) :
    OpenSystem (Config Id Holder Asset K Agent Signal) (Move Agent (Event Id Holder Asset K)) Unit where
  step before move _ after :=
    match move with
    | .wake agent =>
        let history := pop.observe agent before.state :: before.memory agent
        after.state = before.state ∧ after.now = before.now ∧
          after.memory = Function.update before.memory agent history ∧
          after.inFlight = before.inFlight ++
            (match pop.program agent history with
              | none => []
              | some event => [⟨agent, event, before.now, pop.delay agent history⟩])
    | .deliver index =>
        ∃ item, before.inFlight[index]? = some item ∧ item.due = before.now ∧
          after.now = before.now ∧ after.memory = before.memory ∧
          after.inFlight = before.inFlight.eraseIdx index ∧
          (pop.Accepts venue item.agent before.state item.event after.state ∨
            ((¬ ∃ next, pop.Accepts venue item.agent before.state item.event next) ∧
              after.state = before.state))
    | .engine event =>
        after.memory = before.memory ∧ after.now = before.now ∧ after.inFlight = before.inFlight ∧
          Population.IsTrade event ∧ before.state.Step event after.state ∧
          venue.rule before.state event after.state
    | .tick =>
        (∀ item ∈ before.inFlight, before.now < item.due) ∧
          after = { before with now := before.now + 1 }

/-- Nothing in flight is overdue. -/
def OnTime (config : Config Id Holder Asset K Agent Signal) : Prop :=
  ∀ item ∈ config.inFlight, config.now ≤ item.due

theorem onTime_step (pop : TimedPopulation Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {before after : Config Id Holder Asset K Agent Signal}
    {move : Move Agent (Event Id Holder Asset K)}
    (step : (pop.system venue).step before move () after) (onTime : OnTime before) : OnTime after := by
  cases move with
  | wake agent =>
      obtain ⟨_, hnow, _, hflight⟩ := step
      intro item mem
      rw [hflight] at mem
      rw [hnow]
      rcases List.mem_append.mp mem with old | new
      · exact onTime item old
      · revert new
        cases pop.program agent (pop.observe agent before.state :: before.memory agent) with
        | none => simp
        | some event =>
            intro new
            simp only [List.mem_singleton] at new
            subst new
            simp [InFlight.due]
  | deliver index =>
      obtain ⟨_, _, _, hnow, _, hflight, _⟩ := step
      intro item mem
      rw [hflight] at mem
      rw [hnow]
      exact onTime item (List.mem_of_mem_eraseIdx mem)
  | engine event =>
      obtain ⟨_, hnow, hflight, _⟩ := step
      intro item mem
      rw [hflight] at mem
      rw [hnow]
      exact onTime item mem
  | tick =>
      obtain ⟨early, rfl⟩ := step
      intro item mem
      exact early item mem

/-- **Nothing in flight is ever overdue**, along every timed history from an on-time start. -/
theorem inFlight_not_overdue (pop : TimedPopulation Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {first last : Config Id Holder Asset K Agent Signal}
    {moves : List (Move Agent (Event Id Holder Asset K) × Unit)}
    (history : (pop.system venue).Executes first moves last) (start : OnTime first) : OnTime last :=
  StatefulVenue.invariant_of_steps _ OnTime
    (fun _ _ output _ step => by cases output; exact onTime_step pop venue step) history start

/-- **Latency.** A delivered action arrives exactly `delay` ticks after its observation. -/
theorem delivered_after_delay (pop : TimedPopulation Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {before after : Config Id Holder Asset K Agent Signal} {index : ℕ}
    (step : (pop.system venue).step before (.deliver index) () after) :
    ∃ item, before.inFlight[index]? = some item ∧ before.now = item.observedAt + item.delay := by
  obtain ⟨item, found, due, _⟩ := step
  exact ⟨item, found, due.symm⟩

/-- **The faster action wins the race.** When an action is delivered from an on-time
configuration, every action still in flight is due no earlier. -/
theorem faster_wins (pop : TimedPopulation Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {before after : Config Id Holder Asset K Agent Signal} {index : ℕ}
    (onTime : OnTime before) (step : (pop.system venue).step before (.deliver index) () after) :
    ∃ item, before.inFlight[index]? = some item ∧
      ∀ other ∈ before.inFlight, item.due ≤ other.due := by
  obtain ⟨item, found, due, _⟩ := step
  exact ⟨item, found, fun other mem => due ▸ onTime other mem⟩

/-- Two agents that observe at the same time: the one with the shorter decision time
is delivered first. While the slower action is delivered, the faster one is no longer
in flight. -/
theorem faster_agent_first (pop : TimedPopulation Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {before after : Config Id Holder Asset K Agent Signal} {index : ℕ}
    (onTime : OnTime before) (step : (pop.system venue).step before (.deliver index) () after)
    {slow fast : InFlight Agent (Event Id Holder Asset K)}
    (delivered : before.inFlight[index]? = some slow) (sameTime : fast.observedAt = slow.observedAt)
    (quicker : fast.delay < slow.delay) : fast ∉ before.inFlight := by
  intro mem
  obtain ⟨item, found, earliest⟩ := faster_wins pop venue onTime step
  rw [delivered] at found
  cases found
  have := earliest fast mem
  simp only [InFlight.due, sameTime] at this
  omega

/-- **Every timed history is a venue history.** -/
theorem timed_history_is_venue_history (pop : TimedPopulation Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {first last : Config Id Holder Asset K Agent Signal}
    {moves : List (Move Agent (Event Id Holder Asset K) × Unit)}
    (history : (pop.system venue).Executes first moves last) :
    ∃ labels, venue.system.Executes first.state labels last.state := by
  induction history with
  | nil => exact ⟨[], .nil _⟩
  | @cons before next after move output moves first _ ih =>
      obtain ⟨labels, rest⟩ := ih
      cases move with
      | wake agent =>
          obtain ⟨same, _⟩ := first
          exact ⟨labels, by rw [same] at rest; exact rest⟩
      | deliver index =>
          obtain ⟨item, _, _, _, _, _, act⟩ := first
          rcases act with ⟨_, step, rule⟩ | ⟨_, same⟩
          · exact ⟨(item.event, ()) :: labels, .cons ⟨step, rule⟩ rest⟩
          · exact ⟨labels, by rw [same] at rest; exact rest⟩
      | engine event =>
          obtain ⟨_, _, _, _, step, rule⟩ := first
          exact ⟨(event, ()) :: labels, .cons ⟨step, rule⟩ rest⟩
      | tick =>
          obtain ⟨_, rfl⟩ := first
          exact ⟨labels, rest⟩

end TimedPopulation

/-! ## Decision times from Turing machines -/

namespace TimedPopulation

variable {Id Holder Asset K Agent Signal : Type} [CommRing K] {Γin Γout : Type}

/-- Decision time measured by a machine computing the agent's program: its step bound
on the encoded observation history. -/
def machineDelay (pop : Population Id Holder Asset K Agent Signal)
    (encodeHistory : List Signal → List Γin) (encodeAction : Option (Event Id Holder Asset K) → List Γout)
    (machines : ∀ agent, Turing.TM2ComputableInTime encodeHistory encodeAction (pop.program agent))
    (agent : Agent) (history : List Signal) : ℕ :=
  (machines agent).time (encodeHistory history).length

/-- The timed population whose decision times are machine step bounds. -/
def ofMachines (pop : Population Id Holder Asset K Agent Signal)
    (encodeHistory : List Signal → List Γin) (encodeAction : Option (Event Id Holder Asset K) → List Γout)
    (machines : ∀ agent, Turing.TM2ComputableInTime encodeHistory encodeAction (pop.program agent)) :
    TimedPopulation Id Holder Asset K Agent Signal :=
  { pop with delay := machineDelay pop encodeHistory encodeAction machines }

variable [DecidableEq Id] [DecidableEq Asset] [PartialOrder K] [DecidableEq Agent]

/-- **Faster machines win.** If two actions observed at the same time come from agents
whose machines need fewer and more steps respectively, the faster agent's action is no
longer in flight when the slower one is delivered. -/
theorem faster_machine_wins (pop : Population Id Holder Asset K Agent Signal)
    (encodeHistory : List Signal → List Γin) (encodeAction : Option (Event Id Holder Asset K) → List Γout)
    (machines : ∀ agent, Turing.TM2ComputableInTime encodeHistory encodeAction (pop.program agent))
    (venue : Venue Id Holder Asset K)
    {before after : Config Id Holder Asset K Agent Signal} {index : ℕ}
    (onTime : OnTime before)
    (step : ((ofMachines pop encodeHistory encodeAction machines).system venue).step before
      (.deliver index) () after)
    {slow fast : InFlight Agent (Event Id Holder Asset K)}
    (delivered : before.inFlight[index]? = some slow) (sameTime : fast.observedAt = slow.observedAt)
    (quicker : fast.delay < slow.delay) : fast ∉ before.inFlight :=
  faster_agent_first _ venue onTime step delivered sameTime quicker

end TimedPopulation
end MarketMath.Core
