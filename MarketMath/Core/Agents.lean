import MarketMath.Core.Market
import Mathlib.Computability.TuringMachine.Computable

/-! # Agents: closing the open system

So far submissions, cancellations and flows entered the universal market from outside.
Here every such event is produced by an **agent**: a program that sees only its own
observations of the market and decides what to do. The market together with a
population of agents is a closed system. What remains open is

* the programs themselves: theorems quantify over all of them, or over a class such as
  the Turing-computable or polynomial-time programs;
* the schedule, that is, who acts when, and which allowed trade the venue's engine
  executes.

An agent acts for one holder account. It may submit orders for that account, cancel or
reduce that account's live orders, and, if it is an *external* agent (an issuer,
custodian or payment system), move ledger flows. Trades are never emitted by agents:
the venue's engine executes them. An action that is not authorised or not allowed by the
venue is rejected and leaves the market unchanged.

Proved:

* `Step.functional`: the universal market is deterministic given its events;
* `wake_enabled`: an agent can always act, so the system never blocks on an agent;
* `move_deterministic` / `history_determined`: given the programs and the schedule, the
  whole evolution of the market, every price and position included, is uniquely
  determined. Market values are functions of (programs, schedule);
* `generated_history_is_venue_history`: every history of a population is a venue history,
  so every theorem about the universal market and its venues holds for every population;
* `supply_only_from_external_agents`: aggregate supply changes only through flows emitted
  by external agents.

Computability: `ComputableAgent`, `TimeBoundedAgent` and `PolyTimeAgent` say that an
agent's program is realised by a Mathlib `Turing.FinTM2` machine, without a bound, within
a step bound, or within a polynomial bound, under chosen encodings of observation
histories and actions.
-/

namespace MarketMath.Core

universe d h a k x y

section Deterministic

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k}
variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K]

/-- The universal market is deterministic: an event determines the next state. -/
theorem State.Step.functional {state first second : State Id Holder Asset K}
    {event : Event Id Holder Asset K}
    (h₁ : state.Step event first) (h₂ : state.Step event second) : first = second := by
  cases event with
  | submit => exact h₁.2.2.trans h₂.2.2.symm
  | cancel => exact h₁.2.trans h₂.2.symm
  | reduce => exact h₁.2.2.2.trans h₂.2.2.2.symm
  | trade => exact h₁.2.2.2.2.trans h₂.2.2.2.2.symm
  | flow => exact h₁.trans h₂.symm

end Deterministic

/-- A population of agents acting on the universal market. -/
structure Population (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k)
    [AddCommGroup K] (Agent : Type x) (Signal : Type y) where
  /-- The account each agent acts for. -/
  holder : Agent → Holder
  /-- What an agent observes at a state. It may be private and partial. -/
  observe : Agent → State Id Holder Asset K → Signal
  /-- The agent's program: from its observation history (newest first) to an action. -/
  program : Agent → List Signal → Option (Event Id Holder Asset K)
  /-- Agents allowed to move ledger flows: issuers, custodians, payment systems. -/
  external : Agent → Prop

namespace Population

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k} {Agent : Type x}
variable {Signal : Type y}

/-- What an agent may emit at a state. -/
def Authorized [AddCommGroup K] (pop : Population Id Holder Asset K Agent Signal) (agent : Agent)
    (state : State Id Holder Asset K) : Event Id Holder Asset K → Prop
  | .submit _ order => order.owner = pop.holder agent
  | .cancel id => id ∈ state.live ∧ (state.order id).owner = pop.holder agent
  | .reduce id _ => id ∈ state.live ∧ (state.order id).owner = pop.holder agent
  | .trade .. => False
  | .flow _ => pop.external agent

/-- Observation histories of all agents. -/
abbrev Memory (Agent : Type x) (Signal : Type y) := Agent → List Signal

/-- A scheduler's move: an agent wakes up, or the engine executes a trade. -/
inductive Move (Agent : Type x) (Event : Type*)
  | wake (agent : Agent)
  | engine (event : Event)

def IsTrade [AddCommGroup K] : Event Id Holder Asset K → Prop
  | .trade .. => True
  | _ => False

variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K] [DecidableEq Agent]

/-- The venue accepts `event` from `agent` at `state`, leading to `next`. -/
def Accepts (pop : Population Id Holder Asset K Agent Signal) (venue : Venue Id Holder Asset K)
    (agent : Agent) (state : State Id Holder Asset K) (event : Event Id Holder Asset K)
    (next : State Id Holder Asset K) : Prop :=
  pop.Authorized agent state event ∧ state.Step event next ∧ venue.rule state event next

/-- The closed market: universal state and agents' memories. -/
def system (pop : Population Id Holder Asset K Agent Signal) (venue : Venue Id Holder Asset K) :
    OpenSystem (State Id Holder Asset K × Memory Agent Signal)
      (Move Agent (Event Id Holder Asset K)) Unit where
  step before move _ after :=
    match move with
    | .wake agent =>
        let history := pop.observe agent before.1 :: before.2 agent
        after.2 = Function.update before.2 agent history ∧
          match pop.program agent history with
          | none => after.1 = before.1
          | some event =>
              pop.Accepts venue agent before.1 event after.1 ∨
                ((¬ ∃ next, pop.Accepts venue agent before.1 event next) ∧ after.1 = before.1)
    | .engine event =>
        after.2 = before.2 ∧ IsTrade event ∧ before.1.Step event after.1 ∧
          venue.rule before.1 event after.1

/-- An agent can always act: its action is accepted or rejected, never blocked. -/
theorem wake_enabled (pop : Population Id Holder Asset K Agent Signal) (venue : Venue Id Holder Asset K)
    (config : State Id Holder Asset K × Memory Agent Signal) (agent : Agent) :
    ∃ next, (pop.system venue).step config (.wake agent) () next := by
  classical
  rcases hp : pop.program agent (pop.observe agent config.1 :: config.2 agent) with _ | event
  · refine ⟨(config.1, Function.update config.2 agent (pop.observe agent config.1 :: config.2 agent)), ?_⟩
    show _ ∧ _
    refine ⟨rfl, ?_⟩
    rw [hp]
  · by_cases accepted : ∃ next, pop.Accepts venue agent config.1 event next
    · obtain ⟨next, acc⟩ := accepted
      refine ⟨(next, Function.update config.2 agent (pop.observe agent config.1 :: config.2 agent)), ?_⟩
      show _ ∧ _
      refine ⟨rfl, ?_⟩
      rw [hp]
      exact Or.inl acc
    · refine ⟨(config.1, Function.update config.2 agent (pop.observe agent config.1 :: config.2 agent)), ?_⟩
      show _ ∧ _
      refine ⟨rfl, ?_⟩
      rw [hp]
      exact Or.inr ⟨accepted, rfl⟩

/-- Given the move, the next configuration is unique. -/
theorem move_deterministic (pop : Population Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {config first second : State Id Holder Asset K × Memory Agent Signal}
    {move : Move Agent (Event Id Holder Asset K)}
    (h₁ : (pop.system venue).step config move () first)
    (h₂ : (pop.system venue).step config move () second) : first = second := by
  obtain ⟨s₁, m₁⟩ := first
  obtain ⟨s₂, m₂⟩ := second
  cases move with
  | engine event =>
      obtain ⟨hm₁, _, step₁, _⟩ := h₁
      obtain ⟨hm₂, _, step₂, _⟩ := h₂
      simp only at hm₁ hm₂ step₁ step₂
      rw [State.Step.functional step₁ step₂, hm₁, hm₂]
  | wake agent =>
      obtain ⟨hm₁, act₁⟩ := h₁
      obtain ⟨hm₂, act₂⟩ := h₂
      simp only at hm₁ hm₂ act₁ act₂
      have memory : m₁ = m₂ := hm₁.trans hm₂.symm
      subst memory
      congr 1
      revert act₁ act₂
      cases pop.program agent (pop.observe agent config.1 :: config.2 agent) with
      | none => intro a₁ a₂; exact a₁.trans a₂.symm
      | some event =>
          intro a₁ a₂
          rcases a₁ with acc₁ | ⟨none₁, same₁⟩ <;> rcases a₂ with acc₂ | ⟨none₂, same₂⟩
          · exact State.Step.functional acc₁.2.1 acc₂.2.1
          · exact absurd ⟨s₁, acc₁⟩ none₂
          · exact absurd ⟨s₂, acc₂⟩ none₁
          · exact same₁.trans same₂.symm

/-- **The evolution is determined by programs and schedule.** Two runs of the same
schedule from the same configuration end in the same configuration. -/
theorem history_determined (pop : Population Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {config first second : State Id Holder Asset K × Memory Agent Signal}
    {moves : List (Move Agent (Event Id Holder Asset K) × Unit)}
    (h₁ : (pop.system venue).Executes config moves first)
    (h₂ : (pop.system venue).Executes config moves second) : first = second := by
  induction h₁ generalizing second with
  | nil => cases h₂; rfl
  | cons step₁ _ ih =>
      cases h₂ with
      | cons step₂ rest₂ =>
          have := move_deterministic pop venue step₁ step₂
          subst this
          exact ih rest₂

/-- **Every population history is a venue history.** -/
theorem generated_history_is_venue_history (pop : Population Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {config final : State Id Holder Asset K × Memory Agent Signal}
    {moves : List (Move Agent (Event Id Holder Asset K) × Unit)}
    (history : (pop.system venue).Executes config moves final) :
    ∃ labels, venue.system.Executes config.1 labels final.1 ∧
      ∀ label ∈ labels, label.1.externalSupply ≠ 0 →
        ∃ agent, pop.external agent ∧ ∃ movement, label.1 = .flow movement := by
  induction history with
  | nil => exact ⟨[], .nil _, by simp⟩
  | @cons before next after move output moves first _ ih =>
      obtain ⟨labels, rest, flows⟩ := ih
      cases move with
      | engine event =>
          obtain ⟨_, isTrade, step, rule⟩ := first
          refine ⟨(event, ()) :: labels, .cons ⟨step, rule⟩ rest, ?_⟩
          intro label mem nonzero
          rcases List.mem_cons.mp mem with rfl | mem
          · cases event <;> simp_all [IsTrade, Event.externalSupply]
          · exact flows label mem nonzero
      | wake agent =>
          obtain ⟨_, act⟩ := first
          revert act
          cases pop.program agent (pop.observe agent before.1 :: before.2 agent) with
          | none =>
              intro same
              exact ⟨labels, by rw [same] at rest; exact rest, flows⟩
          | some event =>
              intro act
              rcases act with ⟨authorized, step, rule⟩ | ⟨_, same⟩
              · refine ⟨(event, ()) :: labels, .cons ⟨step, rule⟩ rest, ?_⟩
                intro label mem nonzero
                rcases List.mem_cons.mp mem with rfl | mem
                · cases event with
                  | flow movement => exact ⟨agent, authorized, movement, rfl⟩
                  | _ => simp [Event.externalSupply] at nonzero
                · exact flows label mem nonzero
              · exact ⟨labels, by rw [same] at rest; exact rest, flows⟩

end Population

/-! ## Computability of agents -/

namespace Population

variable {Id Holder Asset K Agent Signal : Type} [AddCommGroup K]

/-- The agent's program is computed by a Turing machine under the given encodings. -/
def ComputableAgent {Γin Γout : Type} (pop : Population Id Holder Asset K Agent Signal)
    (encodeHistory : List Signal → List Γin) (encodeAction : Option (Event Id Holder Asset K) → List Γout)
    (agent : Agent) : Prop :=
  Nonempty (Turing.TM2Computable encodeHistory encodeAction (pop.program agent))

/-- The agent's program is computed by a Turing machine within `bound` steps on inputs of
each length. -/
def TimeBoundedAgent {Γin Γout : Type} (pop : Population Id Holder Asset K Agent Signal)
    (encodeHistory : List Signal → List Γin) (encodeAction : Option (Event Id Holder Asset K) → List Γout)
    (bound : ℕ → ℕ) (agent : Agent) : Prop :=
  ∃ machine : Turing.TM2ComputableInTime encodeHistory encodeAction (pop.program agent),
    ∀ n, machine.time n ≤ bound n

/-- The agent's program is computed by a Turing machine in polynomial time. -/
def PolyTimeAgent {Γin Γout : Type} (pop : Population Id Holder Asset K Agent Signal)
    (encodeHistory : List Signal → List Γin) (encodeAction : Option (Event Id Holder Asset K) → List Γout)
    (agent : Agent) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encodeHistory encodeAction (pop.program agent))

theorem PolyTimeAgent.timeBounded {Γin Γout : Type} {pop : Population Id Holder Asset K Agent Signal}
    {encodeHistory : List Signal → List Γin} {encodeAction : Option (Event Id Holder Asset K) → List Γout}
    {agent : Agent} (poly : pop.PolyTimeAgent encodeHistory encodeAction agent) :
    ∃ bound, pop.TimeBoundedAgent encodeHistory encodeAction bound agent := by
  obtain ⟨machine⟩ := poly
  exact ⟨_, machine.toTM2ComputableInTime, fun _ => le_refl _⟩

theorem TimeBoundedAgent.computable {Γin Γout : Type} {pop : Population Id Holder Asset K Agent Signal}
    {encodeHistory : List Signal → List Γin} {encodeAction : Option (Event Id Holder Asset K) → List Γout}
    {bound : ℕ → ℕ} {agent : Agent}
    (bounded : pop.TimeBoundedAgent encodeHistory encodeAction bound agent) :
    pop.ComputableAgent encodeHistory encodeAction agent := by
  obtain ⟨machine, _⟩ := bounded
  exact ⟨machine.toTM2Computable⟩

end Population
end MarketMath.Core
