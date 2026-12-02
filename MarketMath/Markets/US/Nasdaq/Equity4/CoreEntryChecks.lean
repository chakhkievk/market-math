import MarketMath.Markets.US.Nasdaq.Equity4.CoreRefinement
import MarketMath.Markets.US.Nasdaq.Equity4.CoreBridge
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

/-! # Anti-internalization and Limit Order Protection on the universal market

**Anti-internalization (AIQ).** When an incoming order would execute against a resting
order of the same participant group and the incoming order's strategy is active, the
venue does not trade them. Instead it applies a cancellation strategy:

* `cancelOldest` / `cancelNewest` cancel one of the two orders: a universal `cancel`;
* `decrementBoth` lowers both by the smaller size: two universal `reduce` events.

Proved:

* `no_self_trade`: no trade on this venue pairs a resting order with an incoming order
  of the same group whose AIQ strategy is active;
* `aiq_effect_realised`: for every strategy and age, the corresponding universal
  events execute on the venue and the projected Rule 4757 book satisfies exactly
  Nasdaq's `cancellationEffect`.

**Limit Order Protection (LOP).** At submission the venue receives the LOP entry
evidence for the new order. Proved:

* `lop_rejected_never_enters`: an order that LOP rejects can never be submitted;
* `admitted_buy_within_threshold` / `admitted_sell_within_threshold`: an admitted
  in-scope order's limit is within the LOP threshold of its reference quote.
-/

namespace MarketMath.Nasdaq.Equity4.CoreEntryChecks

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement MarketMath.Nasdaq.Equity4.Rule4757

universe u v h a g

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable {Group : Type g}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

abbrev CState (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a) :=
  State (Sigma OrderId) Holder Asset ℚ

structure Environment (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a)
    (Group : Type g) where
  /-- Participant identity at the effective AIQ level, if AIQ applies to the order. -/
  aiqGroup : CState OrderId Holder Asset → Sigma OrderId → Option Group
  /-- Effective AIQ strategy of an order when it is the incoming order. -/
  aiqStrategy : CState OrderId Holder Asset → Sigma OrderId → AIQStrategy
  /-- Which live orders are resting on the book. -/
  resting : CState OrderId Holder Asset → Sigma OrderId → Prop
  /-- LOP entry evidence for a submitted order. -/
  lopEntry : CState OrderId Holder Asset → Sigma OrderId → Option LOPEntry

/-- An incoming order meets a resting order of its own group with AIQ active. -/
def SelfMatch (env : Environment OrderId Holder Asset Group) (state : CState OrderId Holder Asset)
    (incoming resting : Sigma OrderId) : Prop :=
  ∃ group, env.aiqGroup state incoming = some group ∧ env.aiqGroup state resting = some group ∧
    (env.aiqStrategy state incoming).incomingAction ≠ none

def rule (env : Environment OrderId Holder Asset Group) (state : CState OrderId Holder Asset) :
    Core.Event (Sigma OrderId) Holder Asset ℚ → Prop
  | .trade buyer seller _ _ =>
      (env.resting state seller → ¬ SelfMatch env state buyer seller) ∧
        (env.resting state buyer → ¬ SelfMatch env state seller buyer)
  | .submit id terms =>
      ∀ entry, env.lopEntry state id = some entry →
        ¬ entry.rejects ∧ terms.limit = some entry.limit ∧ entry.side.toCore = terms.side
  | _ => True

def venue (base : Venue (Sigma OrderId) Holder Asset ℚ) (env : Environment OrderId Holder Asset Group) :
    Venue (Sigma OrderId) Holder Asset ℚ :=
  CoreRefinement.venue fun state event next => base.rule state event next ∧ rule env state event

/-! ## Anti-internalization -/

theorem no_self_trade {base : Venue (Sigma OrderId) Holder Asset ℚ}
    {env : Environment OrderId Holder Asset Group} {before after : CState OrderId Holder Asset}
    {incoming resting : Sigma OrderId} {price quantity : ℚ}
    (isResting : env.resting before resting) (selfMatch : SelfMatch env before incoming resting) :
    ¬ (venue base env).system.step before (.trade incoming resting price quantity) () after ∧
      ¬ (venue base env).system.step before (.trade resting incoming price quantity) () after := by
  constructor
  · intro step
    exact step.2.2.2.1 isResting selfMatch
  · intro step
    exact step.2.2.2.2 isResting selfMatch

/-- Cancelling one live order: it projects to zero, everything else is unchanged. -/
theorem cancel_one {before after : CState OrderId Holder Asset} {security : Security}
    {order : OrderId security} (step : before.Step (.cancel ⟨security, order⟩) after) :
    project after security order = 0 ∧
      ∀ other : OrderId security, other ≠ order →
        project after security other = project before security other := by
  have book := cancel_projects step
  refine ⟨book.1 security order rfl, fun other ne => book.2 security other ?_⟩
  intro mem
  exact ne (eq_of_heq (Sigma.mk.inj_iff.mp mem).2)

/-- **AIQ effects are universal events.** For every strategy and age there is a run of
universal cancels and reductions on the venue whose effect on the projected book is
exactly Nasdaq's `cancellationEffect`. -/
theorem aiq_effect_realised {base : Venue (Sigma OrderId) Holder Asset ℚ}
    (env : Environment OrderId Holder Asset Group)
    (allowsCancel : ∀ state id next, base.rule state (.cancel id) next)
    (allowsReduce : ∀ state id amount next, base.rule state (.reduce id amount) next)
    (before : CState OrderId Holder Asset) (wf : before.WellFormed)
    {security : Security} {incoming resting : OrderId security}
    (distinct : incoming ≠ resting)
    (incomingLive : (⟨security, incoming⟩ : Sigma OrderId) ∈ before.live)
    (restingLive : (⟨security, resting⟩ : Sigma OrderId) ∈ before.live)
    (strategy : CancellationStrategy) (age : OlderOrder) :
    ∃ labels after, (venue base env).system.Executes before labels after ∧
      cancellationEffect strategy age
        ⟨project before security incoming, project before security resting⟩
        ⟨project after security incoming, project after security resting⟩ := by
  have sigmaNe : (⟨security, incoming⟩ : Sigma OrderId) ≠ ⟨security, resting⟩ :=
    fun same => distinct (eq_of_heq (Sigma.mk.inj_iff.mp same).2)
  -- Cancel one named order.
  have cancelIt : ∀ (target : OrderId security), (⟨security, target⟩ : Sigma OrderId) ∈ before.live →
      ∃ after, (venue base env).system.Executes before [(.cancel ⟨security, target⟩, ())] after ∧
        project after security target = 0 ∧
        ∀ other : OrderId security, other ≠ target →
          project after security other = project before security other := by
    intro target live
    let after : CState OrderId Holder Asset := { before with live := before.live.erase ⟨security, target⟩ }
    have core : before.Step (.cancel ⟨security, target⟩) after := ⟨live, rfl⟩
    exact ⟨after, .cons ⟨core, trivial, allowsCancel _ _ _, trivial⟩ (.nil _), cancel_one core⟩
  cases strategy with
  | cancelOldest | cancelNewest =>
      -- Which order is cancelled depends on the strategy and the age.
      cases age with
      | incoming =>
          first
          | (obtain ⟨after, history, zero, kept⟩ := cancelIt incoming incomingLive
             exact ⟨_, after, history, zero, kept resting (Ne.symm distinct)⟩)
          | (obtain ⟨after, history, zero, kept⟩ := cancelIt resting restingLive
             exact ⟨_, after, history, kept incoming distinct, zero⟩)
      | resting =>
          first
          | (obtain ⟨after, history, zero, kept⟩ := cancelIt resting restingLive
             exact ⟨_, after, history, kept incoming distinct, zero⟩)
          | (obtain ⟨after, history, zero, kept⟩ := cancelIt incoming incomingLive
             exact ⟨_, after, history, zero, kept resting (Ne.symm distinct)⟩)
  | decrementBoth =>
      set removed := min (project before security incoming) (project before security resting)
        with hremoved
      have pi : project before security incoming = before.remaining ⟨security, incoming⟩ :=
        project_live incomingLive
      have pr : project before security resting = before.remaining ⟨security, resting⟩ :=
        project_live restingLive
      rcases (show (0 : ℚ) < removed ∨ removed ≤ 0 from lt_or_ge 0 removed) with positive | nonpos
      · let r₁ := Function.update before.remaining ⟨security, incoming⟩
          (before.remaining ⟨security, incoming⟩ - removed)
        let mid : CState OrderId Holder Asset := { before with remaining := r₁ }
        let r₂ := Function.update r₁ ⟨security, resting⟩ (r₁ ⟨security, resting⟩ - removed)
        let after : CState OrderId Holder Asset := { mid with remaining := r₂ }
        have midResting : mid.remaining ⟨security, resting⟩ = before.remaining ⟨security, resting⟩ := by
          simp [mid, r₁, Function.update_of_ne (Ne.symm sigmaNe)]
        have step₁ : before.Step (.reduce ⟨security, incoming⟩ removed) mid :=
          ⟨incomingLive, positive, by rw [← pi]; exact min_le_left _ _, rfl⟩
        have step₂ : mid.Step (.reduce ⟨security, resting⟩ removed) after :=
          ⟨restingLive, positive, by rw [midResting, ← pr]; exact min_le_right _ _, rfl⟩
        refine ⟨[(.reduce ⟨security, incoming⟩ removed, ()), (.reduce ⟨security, resting⟩ removed, ())],
          after, .cons ⟨step₁, trivial, allowsReduce _ _ _ _, trivial⟩
          (.cons ⟨step₂, trivial, allowsReduce _ _ _ _, trivial⟩ (.nil _)), ?_, ?_⟩
        · show project after security incoming + removed = project before security incoming
          simp [project, after, mid, r₂, r₁, incomingLive, Function.update_of_ne sigmaNe]
        · show project after security resting + removed = project before security resting
          simp [project, after, mid, r₂, r₁, restingLive, Function.update_of_ne (Ne.symm sigmaNe)]
      · have zero : removed = 0 := by
          have : 0 ≤ removed := by
            rw [hremoved, pi, pr]
            exact le_min (wf _ incomingLive) (wf _ restingLive)
          linarith
        refine ⟨[], before, .nil _, ?_, ?_⟩
        · show project before security incoming + removed = project before security incoming
          rw [zero, add_zero]
        · show project before security resting + removed = project before security resting
          rw [zero, add_zero]

/-! ## Limit Order Protection -/

theorem lop_rejected_never_enters {base : Venue (Sigma OrderId) Holder Asset ℚ}
    {env : Environment OrderId Holder Asset Group} {before after : CState OrderId Holder Asset}
    {id : Sigma OrderId} {terms : Core.Order Holder Asset ℚ} {entry : LOPEntry}
    (evidence : env.lopEntry before id = some entry) (rejected : entry.rejects) :
    ¬ (venue base env).system.step before (.submit id terms) () after := by
  intro step
  exact (step.2.2.2 entry evidence).1 rejected

theorem admitted_limit_not_outside {base : Venue (Sigma OrderId) Holder Asset ℚ}
    {env : Environment OrderId Holder Asset Group} {before after : CState OrderId Holder Asset}
    {id : Sigma OrderId} {terms : Core.Order Holder Asset ℚ} {entry : LOPEntry}
    (evidence : env.lopEntry before id = some entry)
    (step : (venue base env).system.step before (.submit id terms) () after)
    (inScope : entry.inScope) {reference : ℚ} (quoted : entry.reference = some reference)
    (eligible : lopReferenceEligible entry.side reference) :
    ¬ lopOutside entry.side entry.limit reference ∧ terms.limit = some entry.limit := by
  obtain ⟨admitted, limit, _⟩ := step.2.2.2 entry evidence
  exact ⟨fun outside => admitted ⟨inScope, reference, quoted, eligible, outside⟩, limit⟩

/-- An admitted in-scope buy has a limit at most the LOP threshold above its reference. -/
theorem admitted_buy_within_threshold {base : Venue (Sigma OrderId) Holder Asset ℚ}
    {env : Environment OrderId Holder Asset Group} {before after : CState OrderId Holder Asset}
    {id : Sigma OrderId} {terms : Core.Order Holder Asset ℚ} {entry : LOPEntry}
    (evidence : env.lopEntry before id = some entry)
    (step : (venue base env).system.step before (.submit id terms) () after)
    (buy : entry.side = .buy) (inScope : entry.inScope) {offer : ℚ}
    (quoted : entry.nationalOffer = some offer) :
    entry.limit ≤ lopThreshold .buy offer := by
  have reference : entry.reference = some offer := by simp [LOPEntry.reference, buy, quoted]
  have result := admitted_limit_not_outside evidence step inScope reference (by rw [buy]; trivial)
  rw [buy] at result
  exact not_lt.mp result.1

/-- An admitted in-scope sell with an eligible bid has a limit at least the LOP threshold
below that bid. -/
theorem admitted_sell_within_threshold {base : Venue (Sigma OrderId) Holder Asset ℚ}
    {env : Environment OrderId Holder Asset Group} {before after : CState OrderId Holder Asset}
    {id : Sigma OrderId} {terms : Core.Order Holder Asset ℚ} {entry : LOPEntry}
    (evidence : env.lopEntry before id = some entry)
    (step : (venue base env).system.step before (.submit id terms) () after)
    (sell : entry.side = .sell) (inScope : entry.inScope) {bid : ℚ}
    (quoted : entry.nationalBid = some bid) (eligibleBid : (1 / 2 : ℚ) < bid) :
    lopThreshold .sell bid ≤ entry.limit := by
  have reference : entry.reference = some bid := by simp [LOPEntry.reference, sell, quoted]
  have result := admitted_limit_not_outside evidence step inScope reference
    (by rw [sell]; exact eligibleBid)
  rw [sell] at result
  exact not_lt.mp result.1

end MarketMath.Nasdaq.Equity4.CoreEntryChecks
