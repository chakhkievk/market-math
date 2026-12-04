import MarketMath.Core.Agents
import MarketMath.Core.Gain

/-! # Edge

**Edge is what an agent's action makes the other holders lose to it over an interval.**

Given the programs and the schedule, a population's evolution is determined
(`Population.history_determined`). Over an interval (a start configuration and a schedule), two
histories are compared:

* the **actual** history, in which agent `A` runs its program;
* the **baseline** history, in which the same population runs with `A` idle
  (`Population.idle`): every other program is unchanged and `A` never acts.

For each asset `x`, the **edge** of `A` is the amount by which all other holders together hold
less at the end of the actual history than at the end of the baseline:

    edge A baseline actual x = Σ_{j ≠ A} (baseline x j - actual x j)     (`edge`, `others`).

`A` **has edge** on the interval when this is weakly positive in every asset and strictly
positive in one (`HasEdge`): the action makes somebody lose, and the loss goes to `A`. A
guaranteed edge holds over a whole class of intervals (every behaviour of the environment the
class allows, `GuaranteedEdge`). Edge in the limit, a positive expectation repeated, is the
expectation of the same quantity.

Proved:

* `edge_eq_gain`: if the two histories end with the same supply of every asset, **the edge is
  exactly `A`'s own gain over the baseline**. Taking from others and making money are the same
  thing;
* `edge_eq_gain_of_no_external`: this holds whenever no agent may move ledger flows, because
  then both histories conserve supply (`Market.venue_supply_conserved`);
* `hasEdge_iff_ledgerGain`: so having edge is having an (L)-gain over the baseline
  (`Gain.LedgerGain`);
* `exists_loser`: **positive edge in an asset means some other holder lost in it**;
* `idle_edge_zero`: an agent that does nothing has no edge.
-/

namespace MarketMath.Core

universe d h a k x y

open Positions

section Ledger

variable {Holder : Type h} {Asset : Type a} {G : Type k} [AddCommGroup G]

/-- Total position of everyone except `A` in one asset. -/
noncomputable def others (A : Holder) (f : Holder →₀ G) : G := total f - f A

/-- **Edge** of `A` in asset `x`: what the other holders hold less at the end of the actual
history than at the end of the baseline. -/
noncomputable def edge (A : Holder) (baseline actual : Positions Holder Asset G) (x : Asset) : G :=
  others A (baseline x) - others A (actual x)

/-- **Edge is own gain when supply is the same.** -/
theorem edge_eq_gain (A : Holder) {baseline actual : Positions Holder Asset G}
    (same : supply baseline = supply actual) (x : Asset) :
    edge A baseline actual x = actual x A - baseline x A := by
  have hx := congrFun same x
  simp only [supply_apply] at hx
  simp only [edge, others, hx]
  abel

variable [LinearOrder G] [IsOrderedAddMonoid G]

/-- `A` has edge: the others lose weakly in every asset and strictly in one. -/
def HasEdge (A : Holder) (baseline actual : Positions Holder Asset G) : Prop :=
  (∀ x, 0 ≤ edge A baseline actual x) ∧ ∃ x, 0 < edge A baseline actual x

/-- Guaranteed edge over a class of intervals, each given by its baseline and actual ending. -/
def GuaranteedEdge (A : Holder) (runs : Set (Positions Holder Asset G × Positions Holder Asset G)) :
    Prop :=
  ∀ run ∈ runs, HasEdge A run.1 run.2

/-- **Having edge is gaining over the baseline**, when supply is the same. -/
theorem hasEdge_iff_ledgerGain (A : Holder) {baseline actual : Positions Holder Asset G}
    (same : supply baseline = supply actual) :
    HasEdge A baseline actual ↔ Gain.LedgerGain A baseline actual := by
  simp only [HasEdge, Gain.LedgerGain, edge_eq_gain A same, sub_nonneg, sub_pos]

/-- **Edge is somebody's loss.** If `A`'s edge in asset `x` is positive, some other holder ends
with less of `x` than in the baseline. -/
theorem exists_loser (A : Holder) (baseline actual : Positions Holder Asset G) (x : Asset)
    (pos : 0 < edge A baseline actual x) :
    ∃ j, j ≠ A ∧ actual x j < baseline x j := by
  classical
  set d : Holder →₀ G := baseline x - actual x with hd
  have key : edge A baseline actual x = total d - d A := by
    simp only [edge, others, hd, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    abel
  have tot : total d = ∑ j ∈ d.support, d j := by
    simp [total, Finsupp.liftAddHom_apply, Finsupp.sum]
  rw [key, tot] at pos
  by_cases hA : A ∈ d.support
  · rw [← Finset.add_sum_erase _ _ hA] at pos
    have : 0 < ∑ j ∈ d.support.erase A, d j := by simpa using pos
    obtain ⟨j, hj, hpos⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : G)) (g := d)
      (by rw [Finset.sum_const_zero]; exact this)
    refine ⟨j, Finset.ne_of_mem_erase hj, ?_⟩
    simpa [hd, sub_pos] using hpos
  · have hA0 : d A = 0 := Finsupp.notMem_support_iff.1 hA
    rw [hA0, sub_zero] at pos
    obtain ⟨j, hj, hpos⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : G)) (g := d)
      (by rw [Finset.sum_const_zero]; exact pos)
    refine ⟨j, fun h => hA (h ▸ hj), ?_⟩
    simpa [hd, sub_pos] using hpos

end Ledger

namespace Population

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k} {Agent : Type x}
variable {Signal : Type y}

/-- The same population with `A` idle: `A`'s program never acts; every other program is
unchanged. -/
def idle [AddCommGroup K] [DecidableEq Agent] (pop : Population Id Holder Asset K Agent Signal)
    (A : Agent) : Population Id Holder Asset K Agent Signal :=
  { pop with program := Function.update pop.program A fun _ => none }

variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K] [DecidableEq Agent]

omit [DecidableEq Id] [DecidableEq Asset] [PartialOrder K] in
/-- An agent that already does nothing is its own baseline. -/
theorem idle_of_idle (pop : Population Id Holder Asset K Agent Signal) {A : Agent}
    (never : ∀ hist, pop.program A hist = none) : pop.idle A = pop := by
  cases pop
  simp only [idle, Population.mk.injEq, and_true, true_and]
  funext B hist
  by_cases h : B = A
  · subst h
    simp only [Function.update_self]
    exact (never hist).symm
  · simp [Function.update, h]

/-- **An idle agent has no edge.** Running the same schedule, the actual and baseline
histories coincide. -/
theorem idle_edge_zero (pop : Population Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) {A : Agent} (never : ∀ hist, pop.program A hist = none)
    {start actual baseline : State Id Holder Asset K × Memory Agent Signal}
    {moves : List (Move Agent (Event Id Holder Asset K) × Unit)}
    (hact : (pop.system venue).Executes start moves actual)
    (hbase : ((pop.idle A).system venue).Executes start moves baseline) (asset : Asset) :
    edge (pop.holder A) baseline.1.ledger actual.1.ledger asset = 0 := by
  rw [idle_of_idle pop never] at hbase
  rw [history_determined pop venue hbase hact, edge, sub_self]

/-- Without agents that move ledger flows, every population history conserves supply. -/
theorem supply_conserved_of_no_external (pop : Population Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) (noExternal : ∀ B, ¬ pop.external B)
    {start final : State Id Holder Asset K × Memory Agent Signal}
    {moves : List (Move Agent (Event Id Holder Asset K) × Unit)}
    (history : (pop.system venue).Executes start moves final) :
    supply final.1.ledger = supply start.1.ledger := by
  obtain ⟨labels, run, flows⟩ := generated_history_is_venue_history pop venue history
  refine State.venue_supply_conserved venue run fun label mem => ?_
  by_contra nonzero
  obtain ⟨B, ext, _⟩ := flows label mem nonzero
  exact noExternal B ext

/-- **Edge is own gain.** If no agent may move ledger flows, `A`'s edge over any interval is
exactly its own gain over the baseline, asset by asset. -/
theorem edge_eq_gain_of_no_external (pop : Population Id Holder Asset K Agent Signal)
    (venue : Venue Id Holder Asset K) (noExternal : ∀ B, ¬ pop.external B) (A : Agent)
    {start actual baseline : State Id Holder Asset K × Memory Agent Signal}
    {moves moves' : List (Move Agent (Event Id Holder Asset K) × Unit)}
    (hact : (pop.system venue).Executes start moves actual)
    (hbase : ((pop.idle A).system venue).Executes start moves' baseline) (asset : Asset) :
    edge (pop.holder A) baseline.1.ledger actual.1.ledger asset =
      actual.1.ledger asset (pop.holder A) - baseline.1.ledger asset (pop.holder A) := by
  apply edge_eq_gain
  rw [supply_conserved_of_no_external pop venue noExternal hact,
    supply_conserved_of_no_external (pop.idle A) venue noExternal hbase]

end Population

end MarketMath.Core
