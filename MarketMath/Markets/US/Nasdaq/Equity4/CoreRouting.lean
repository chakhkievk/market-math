import MarketMath.Core.StatefulVenue
import MarketMath.Markets.US.Nasdaq.Equity4.RouteLifecycle
import Mathlib.Algebra.Order.Ring.Rat

/-! # Nasdaq routing (Rule 4758) on the universal market

In the universal market every venue's orders are orders of one market. A routed lot is
a universal order whose shares are, for a time, located at another market center. The
Rule 4758 lot ledger (`Rule4758.Lot`) is the internal state of a stateful venue:

* **send**, **return**, **cancel request** and **disposal** of a lot are internal
  steps governed by `Rule4758.LotRule` for the order's routing strategy;
* an **away fill** is a universal trade of the lot's order. It is allowed only while
  the lot is away, against an order located at the same center, and it records the
  fill in the lot (`LotRule … (.fill center shares)`);
* an **away cancellation** is a universal cancel of the lot's order, recorded as a
  confirmed cancel of the remaining shares. A returned lot may be cancelled through the
  Nasdaq disposal rule;
* a submission may open a fresh lot for the new order.

Results:

* `coupled_step` / `coupled_history`: while a lot is not terminal, its `remaining`
  equals the order's universal remaining quantity if the order is live, and is zero
  otherwise. The venue's private lot ledger never contradicts the universal market;
* `lot_total_history`: a lot's total (remaining + executed away + canceled + released)
  never changes after the lot is opened;
* `routed_shares_accounted`: combining both, at every point the universal remaining
  quantity of a live routed order plus its shares executed away, canceled and released
  equals the lot size. No routed share is lost or created;
* `doti_never_posts`: a DOTI lot cannot be posted back to the Nasdaq book. The strategy
  restriction of `LotRule` holds on the universal market.

Out of scope: the venue-specific policies of away destinations, ISO sweep evidence and
Rule 4758(b)–(d) clearance records.
-/

namespace MarketMath.Nasdaq.Equity4.CoreRouting

open MarketMath.Core MarketMath.Nasdaq.Equity4.Rule4758

universe d h a c t

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {Center : Type c} {Time : Type t}
variable [DecidableEq Id] [DecidableEq Asset]

abbrev CState (Id : Type d) (Holder : Type h) (Asset : Type a) := State Id Holder Asset ℚ

/-- The lot ledger: the routed lot of an order, if any. -/
abbrev Lots (Id : Type d) (Center : Type c) (Time : Type t) := Id → Option (Lot Center Time)

structure Environment (Id : Type d) (Holder : Type h) (Asset : Type a) (Center : Type c) where
  strategyOf : Id → Strategy
  /-- Where an order that is not a routed lot rests, if away from Nasdaq. -/
  awayAt : CState Id Holder Asset → Id → Option Center

inductive Internal (Id : Type d) (Center : Type c) (Time : Type t)
  | send (order : Id) (center : Center)
  | requestCancel (order : Id) (center : Center)
  | receiveReturn (order : Id) (center : Center) (atTime : Time)
  | dispose (order : Id) (disposition : LotDisposition)

def Internal.order : Internal Id Center Time → Id
  | .send order _ | .requestCancel order _ | .receiveReturn order _ _ | .dispose order _ => order

def Internal.action : Internal Id Center Time → LotAction Center Time
  | .send _ center => .send center
  | .requestCancel _ center => .requestCancel center
  | .receiveReturn _ center atTime => .receiveReturn center atTime
  | .dispose _ disposition => .disposeNasdaq disposition

def Unchanged (before after : Lots Id Center Time) (ids : Set Id) : Prop :=
  ∀ id, id ∉ ids → after id = before id

def isTerminal : LotLocation Center Time → Bool
  | .terminal => true
  | _ => false

omit [DecidableEq Id] [DecidableEq Asset] in
theorem isTerminal_iff {location : LotLocation Center Time} :
    isTerminal location = true ↔ location = .terminal := by
  cases location <;> simp [isTerminal]

/-- How one leg of a trade affects its lot. -/
def LegRule (env : Environment Id Holder Asset Center) (state : CState Id Holder Asset)
    (lots next : Lots Id Center Time) (leg other : Id) (quantity : ℚ) : Prop :=
  match lots leg with
  | none => next leg = none
  | some lot =>
      if isTerminal lot.location then next leg = some lot
      else ∃ center, ∃ shares : ℕ, quantity = shares ∧ env.awayAt state other = some center ∧
        ∃ after, next leg = some after ∧ LotRule (env.strategyOf leg) lot after (.fill center shares)

def CancelRule (env : Environment Id Holder Asset Center) (lots next : Lots Id Center Time)
    (order : Id) : Prop :=
  match lots order with
  | none => next order = none
  | some lot =>
      match lot.location with
      | .terminal => next order = some lot
      | .ready => False
      | .away center =>
          (lot.remaining = 0 ∧ next order = some lot) ∨
            ∃ after, next order = some after ∧
              LotRule (env.strategyOf order) lot after (.confirmCancel center lot.remaining)
      | .returned _ _ =>
          ∃ after, next order = some after ∧
            LotRule (env.strategyOf order) lot after (.disposeNasdaq .cancel)

def ledgerRule (env : Environment Id Holder Asset Center) (state : CState Id Holder Asset)
    (lots : Lots Id Center Time) : Core.Event Id Holder Asset ℚ → Lots Id Center Time → Prop
  | .trade buyer seller _ quantity, next =>
      LegRule env state lots next buyer seller quantity ∧ LegRule env state lots next seller buyer quantity ∧
        Unchanged lots next {buyer, seller}
  | .cancel order, next => CancelRule env lots next order ∧ Unchanged lots next {order}
  | .reduce order _, next => (∀ lot, lots order = some lot → lot.location = .terminal) ∧ next = lots
  | .submit order terms, next =>
      (next order = none ∨ ∃ shares : ℕ, (shares : ℚ) = terms.quantity ∧
        next order = some ⟨.ready, shares, 0, 0, 0⟩) ∧ Unchanged lots next {order}
  | .flow _, next => next = lots

def internalRule (env : Environment Id Holder Asset Center) (_ : CState Id Holder Asset)
    (lots : Lots Id Center Time) (action : Internal Id Center Time) (next : Lots Id Center Time) : Prop :=
  ∃ lot after, lots action.order = some lot ∧ next action.order = some after ∧
    LotRule (env.strategyOf action.order) lot after action.action ∧ Unchanged lots next {action.order}

/-- Nasdaq routing over a base venue. -/
def venue (base : Venue Id Holder Asset ℚ) (env : Environment Id Holder Asset Center) :
    StatefulVenue Id Holder Asset ℚ (Lots Id Center Time) (Internal Id Center Time) where
  rule before lots event after next := base.rule before event after ∧ ledgerRule env before lots event next
  internal := internalRule env

/-! ## The coupling invariant -/

def Coupled (pair : CState Id Holder Asset × Lots Id Center Time) : Prop :=
  ∀ id lot, pair.2 id = some lot → lot.location ≠ .terminal →
    (id ∈ pair.1.live → pair.1.remaining id = lot.remaining) ∧
      (id ∉ pair.1.live → lot.remaining = 0)

omit [DecidableEq Id] [DecidableEq Asset] in
/-- Lot rules other than fill and confirmed cancel keep `remaining`; closing makes the
lot terminal. -/
theorem internal_keeps_or_closes {strategy : Strategy} {lot after : Lot Center Time}
    {action : Internal Id Center Time} (rule : LotRule strategy lot after action.action) :
    after.location = .terminal ∨ after.remaining = lot.remaining := by
  cases action with
  | send _ center => obtain ⟨_, _, rfl⟩ := rule; exact Or.inr rfl
  | requestCancel _ center => right; rw [rule.2]
  | receiveReturn _ center atTime => obtain ⟨_, _, rfl⟩ := rule; exact Or.inr rfl
  | dispose _ disposition =>
      left
      have closed : after = lot.close disposition := rule.2.2
      cases disposition <;> rw [closed] <;> rfl

omit [DecidableEq Id] [DecidableEq Asset] in
theorem leg_coupled {env : Environment Id Holder Asset Center} {state : CState Id Holder Asset}
    {lots next : Lots Id Center Time} {leg other : Id} {quantity remainingBefore remainingAfter : ℚ}
    (rule : LegRule env state lots next leg other quantity)
    (debit : remainingAfter = remainingBefore - quantity)
    (before : ∀ lot, lots leg = some lot → lot.location ≠ .terminal → remainingBefore = lot.remaining)
    {lot : Lot Center Time} (now : next leg = some lot) (notTerm : lot.location ≠ .terminal) :
    remainingAfter = lot.remaining := by
  unfold LegRule at rule
  rcases hl : lots leg with _ | old
  · rw [hl] at rule; rw [rule] at now; cases now
  · rw [hl] at rule
    by_cases term : isTerminal old.location = true
    · simp only [term, ↓reduceIte] at rule
      rw [rule] at now; cases now; exact absurd (isTerminal_iff.mp term) notTerm
    · simp only [term, Bool.false_eq_true, ↓reduceIte] at rule
      obtain ⟨center, shares, rfl, _, after, seen, fill⟩ := rule
      rw [seen] at now; cases now
      obtain ⟨_, _, room, rfl⟩ := fill
      rw [debit, before old hl (fun e => term (isTerminal_iff.mpr e))]
      push_cast [Nat.cast_sub room]
      ring

theorem coupled_step (base : Venue Id Holder Asset ℚ) (env : Environment Id Holder Asset Center)
    {before after : CState Id Holder Asset × Lots Id Center Time}
    {label : StatefulVenue.Label Id Holder Asset ℚ (Internal Id Center Time)}
    (step : (venue base env).system.step before label () after) (coupled : Coupled before) :
    Coupled after := by
  obtain ⟨s, l⟩ := before
  obtain ⟨s', l'⟩ := after
  cases label with
  | internal action =>
      obtain ⟨same, lot, next, seen, seenAfter, rule, outside⟩ := step
      change s' = s at same
      change l action.order = some lot at seen
      change l' action.order = some next at seenAfter
      change Unchanged l l' _ at outside
      subst same
      intro id now nowSeen notTerm
      change l' id = some now at nowSeen
      show (id ∈ s'.live → s'.remaining id = now.remaining) ∧ (id ∉ s'.live → now.remaining = 0)
      by_cases here : id = action.order
      · subst here
        rw [seenAfter] at nowSeen
        cases nowSeen
        rcases internal_keeps_or_closes rule with closed | kept
        · exact absurd closed notTerm
        · have old : lot.location ≠ .terminal →
              (action.order ∈ s'.live → s'.remaining action.order = lot.remaining) ∧
                (action.order ∉ s'.live → lot.remaining = 0) := coupled action.order lot seen
          have lotOpen : lot.location ≠ .terminal := by
            intro term
            cases action <;> simp [Internal.action, LotRule, term] at rule
          rw [kept]
          exact old lotOpen
      · rw [outside id here] at nowSeen
        exact coupled id now nowSeen notTerm
  | external event =>
      obtain ⟨core, _, rule⟩ := step
      simp only at core rule
      cases event with
      | trade buyer seller price quantity =>
          obtain ⟨buyerLive, sellerLive, distinct, _, rfl⟩ := core
          obtain ⟨buyerRule, sellerRule, outside⟩ := rule
          intro id now nowSeen notTerm
          change l' id = some now at nowSeen
          simp only at nowSeen ⊢
          by_cases isSeller : id = seller
          · subst isSeller
            refine ⟨fun _ => ?_, fun dead => absurd sellerLive dead⟩
            simp only [Function.update_self]
            exact leg_coupled sellerRule rfl (fun lot seen o => (coupled id lot seen o).1 sellerLive)
              nowSeen notTerm
          · by_cases isBuyer : id = buyer
            · subst isBuyer
              refine ⟨fun _ => ?_, fun dead => absurd buyerLive dead⟩
              simp only [Function.update_of_ne isSeller, Function.update_self]
              exact leg_coupled buyerRule rfl (fun lot seen o => (coupled id lot seen o).1 buyerLive)
                nowSeen notTerm
            · have notLeg : id ∉ ({buyer, seller} : Set Id) := by simp [isBuyer, isSeller]
              rw [outside id notLeg] at nowSeen
              simp only [Function.update_of_ne isSeller, Function.update_of_ne isBuyer]
              exact coupled id now nowSeen notTerm
      | cancel order =>
          obtain ⟨wasLive, rfl⟩ := core
          obtain ⟨cancelRule, outside⟩ := rule
          intro id now nowSeen notTerm
          change l' id = some now at nowSeen
          simp only at ⊢
          by_cases here : id = order
          · subst here
            refine ⟨fun live => absurd live (Finset.notMem_erase _ _), fun _ => ?_⟩
            unfold CancelRule at cancelRule
            rcases hl : l id with _ | old
            · rw [hl] at cancelRule; rw [cancelRule] at nowSeen; cases nowSeen
            · rcases hloc : old.location with _ | center | ⟨center, atTime⟩ | _
              · simp only [hl, hloc] at cancelRule
              · simp only [hl, hloc] at cancelRule
                rcases cancelRule with ⟨zero, same⟩ | ⟨after, seen, confirm⟩
                · rw [same] at nowSeen; cases nowSeen; exact zero
                · rw [seen] at nowSeen; cases nowSeen
                  obtain ⟨_, _, _, rfl⟩ := confirm
                  simp
              · simp only [hl, hloc] at cancelRule
                obtain ⟨after, seen, dispose⟩ := cancelRule
                rw [seen] at nowSeen; cases nowSeen
                have closed : now = old.close .cancel := dispose.2.2
                exact absurd (by rw [closed]; rfl) notTerm
              · simp only [hl, hloc] at cancelRule
                rw [cancelRule] at nowSeen; cases nowSeen; exact absurd hloc notTerm
          · rw [outside id here] at nowSeen
            have old := coupled id now nowSeen notTerm
            exact ⟨fun live => old.1 (Finset.mem_of_mem_erase live),
              fun dead => old.2 (fun live => dead (Finset.mem_erase.mpr ⟨here, live⟩))⟩
      | reduce order amount =>
          obtain ⟨_, _, _, rfl⟩ := core
          obtain ⟨onlyTerminal, same⟩ := rule
          change l' = l at same
          intro id now nowSeen notTerm
          change l' id = some now at nowSeen
          rw [same] at nowSeen
          have old := coupled id now nowSeen notTerm
          by_cases here : id = order
          · subst here; exact absurd (onlyTerminal now nowSeen) notTerm
          · show (id ∈ s.live → Function.update s.remaining order _ id = _) ∧ (id ∉ s.live → _)
            rw [Function.update_of_ne here]
            exact old
      | submit order terms =>
          obtain ⟨fresh, positive, rfl⟩ := core
          obtain ⟨opened, outside⟩ := rule
          intro id now nowSeen notTerm
          change l' id = some now at nowSeen
          simp only at ⊢
          by_cases here : id = order
          · subst here
            rcases opened with none | ⟨shares, cast, seen⟩
            · rw [none] at nowSeen; cases nowSeen
            · rw [seen] at nowSeen; cases nowSeen
              exact ⟨fun _ => by simp [cast], fun dead => absurd (Finset.mem_insert_self _ _) dead⟩
          · rw [outside id here] at nowSeen
            have old := coupled id now nowSeen notTerm
            refine ⟨fun live => ?_, fun dead => old.2 (fun live => dead (Finset.mem_insert_of_mem live))⟩
            rw [Function.update_of_ne here]
            exact old.1 ((Finset.mem_insert.mp live).resolve_left here)
      | flow movement =>
          subst core
          change l' = l at rule
          subst rule
          exact coupled

theorem coupled_history (base : Venue Id Holder Asset ℚ) (env : Environment Id Holder Asset Center)
    {before after : CState Id Holder Asset × Lots Id Center Time}
    {labels : List (StatefulVenue.Label Id Holder Asset ℚ (Internal Id Center Time) × Unit)}
    (history : (venue base env).system.Executes before labels after) (initial : Coupled before) :
    Coupled after :=
  StatefulVenue.invariant_of_steps _ Coupled
    (fun _ _ output _ step => by cases output; exact coupled_step base env step) history initial

/-! ## Lot totals -/

/-- Labels that do not reopen the lot of `order`. -/
def KeepsLot (order : Id) : StatefulVenue.Label Id Holder Asset ℚ (Internal Id Center Time) × Unit → Prop
  | (.external (.submit id _), _) => id ≠ order
  | _ => True

theorem lot_total_step (base : Venue Id Holder Asset ℚ) (env : Environment Id Holder Asset Center)
    {before after : CState Id Holder Asset × Lots Id Center Time} {order : Id} {total : ℕ}
    {label : StatefulVenue.Label Id Holder Asset ℚ (Internal Id Center Time)}
    (step : (venue base env).system.step before label () after) (keeps : KeepsLot order (label, ()))
    (invariant : ∀ lot, before.2 order = some lot → lot.total = total) :
    ∀ lot, after.2 order = some lot → lot.total = total := by
  obtain ⟨s, l⟩ := before
  obtain ⟨s', l'⟩ := after
  intro now nowSeen
  change l' order = some now at nowSeen
  cases label with
  | internal action =>
      obtain ⟨_, lot, next, seen, seenAfter, rule, outside⟩ := step
      change l action.order = some lot at seen
      change l' action.order = some next at seenAfter
      change Unchanged l l' _ at outside
      have inv : ∀ lot, l order = some lot → lot.total = total := invariant
      by_cases here : order = action.order
      · subst here
        rw [seenAfter] at nowSeen; cases nowSeen
        rw [lot_step_conserves_shares rule]
        exact inv lot seen
      · rw [outside order here] at nowSeen
        exact inv now nowSeen
  | external event =>
      obtain ⟨_, _, rule⟩ := step
      simp only at rule
      cases event with
      | trade buyer seller price quantity =>
          obtain ⟨buyerRule, sellerRule, outside⟩ := rule
          have legTotal : ∀ {leg other : Id}, LegRule env s l l' leg other quantity → l' leg = some now →
              (∀ lot, l leg = some lot → lot.total = total) → now.total = total := by
            intro leg other legRule seenNow inv
            unfold LegRule at legRule
            rcases hl : l leg with _ | old
            · rw [hl] at legRule; rw [legRule] at seenNow; cases seenNow
            · rw [hl] at legRule
              by_cases term : isTerminal old.location = true
              · simp only [term, ↓reduceIte] at legRule; rw [legRule] at seenNow; cases seenNow
                exact inv _ hl
              · simp only [term, Bool.false_eq_true, ↓reduceIte] at legRule
                obtain ⟨_, _, _, _, after, seen, fill⟩ := legRule
                rw [seen] at seenNow; cases seenNow
                rw [lot_step_conserves_shares fill]; exact inv _ hl
          by_cases isBuyer : order = buyer
          · subst isBuyer; exact legTotal buyerRule nowSeen invariant
          · by_cases isSeller : order = seller
            · subst isSeller; exact legTotal sellerRule nowSeen invariant
            · rw [outside order (by simp [isBuyer, isSeller])] at nowSeen
              exact invariant now nowSeen
      | cancel id =>
          obtain ⟨cancelRule, outside⟩ := rule
          by_cases here : order = id
          · subst here
            unfold CancelRule at cancelRule
            rcases hl : l order with _ | old
            · rw [hl] at cancelRule; rw [cancelRule] at nowSeen; cases nowSeen
            · rcases hloc : old.location with _ | center | ⟨center, atTime⟩ | _
              · simp only [hl, hloc] at cancelRule
              · simp only [hl, hloc] at cancelRule
                rcases cancelRule with ⟨_, same⟩ | ⟨after, seen, confirm⟩
                · rw [same] at nowSeen; cases nowSeen; exact invariant _ hl
                · rw [seen] at nowSeen; cases nowSeen
                  rw [lot_step_conserves_shares confirm]; exact invariant _ hl
              · simp only [hl, hloc] at cancelRule
                obtain ⟨after, seen, dispose⟩ := cancelRule
                rw [seen] at nowSeen; cases nowSeen
                rw [lot_step_conserves_shares dispose]; exact invariant _ hl
              · simp only [hl, hloc] at cancelRule
                rw [cancelRule] at nowSeen; cases nowSeen; exact invariant _ hl
          · rw [outside order here] at nowSeen
            exact invariant now nowSeen
      | reduce id amount =>
          obtain ⟨_, same⟩ := rule
          change l' = l at same
          rw [same] at nowSeen
          exact invariant now nowSeen
      | submit id terms =>
          obtain ⟨_, outside⟩ := rule
          have ne : order ≠ id := fun same => keeps (same ▸ rfl)
          rw [outside order ne] at nowSeen
          exact invariant now nowSeen
      | flow movement =>
          change l' = l at rule
          subst rule
          exact invariant now nowSeen

theorem lot_total_history (base : Venue Id Holder Asset ℚ) (env : Environment Id Holder Asset Center)
    {before after : CState Id Holder Asset × Lots Id Center Time} {order : Id} {total : ℕ}
    {labels : List (StatefulVenue.Label Id Holder Asset ℚ (Internal Id Center Time) × Unit)}
    (history : (venue base env).system.Executes before labels after)
    (keeps : ∀ label ∈ labels, KeepsLot order label)
    (initial : ∀ lot, before.2 order = some lot → lot.total = total) :
    ∀ lot, after.2 order = some lot → lot.total = total := by
  induction history with
  | nil state => exact initial
  | cons first _ ih =>
      exact ih (fun label mem => keeps label (List.mem_cons_of_mem _ mem))
        (lot_total_step base env first (keeps _ List.mem_cons_self) initial)

/-- **Every routed share is accounted for.** For a live routed order whose lot is not
terminal, universal remaining + executed away + canceled + released = lot size. -/
theorem routed_shares_accounted (base : Venue Id Holder Asset ℚ) (env : Environment Id Holder Asset Center)
    {before after : CState Id Holder Asset × Lots Id Center Time} {order : Id} {total : ℕ}
    {labels : List (StatefulVenue.Label Id Holder Asset ℚ (Internal Id Center Time) × Unit)}
    (history : (venue base env).system.Executes before labels after)
    (coupled : Coupled before) (keeps : ∀ label ∈ labels, KeepsLot order label)
    (initial : ∀ lot, before.2 order = some lot → lot.total = total)
    {lot : Lot Center Time} (tracked : after.2 order = some lot) (notTerm : lot.location ≠ .terminal)
    (live : order ∈ after.1.live) :
    after.1.remaining order + lot.executedAway + lot.canceled + lot.released = total := by
  have remaining := (coupled_history base env history coupled order lot tracked notTerm).1 live
  have sum := lot_total_history base env history keeps initial lot tracked
  unfold Lot.total at sum
  rw [remaining]
  exact_mod_cast sum

/-- A DOTI lot can never be posted back to the Nasdaq book on this venue. -/
theorem doti_never_posts {base : Venue Id Holder Asset ℚ} {env : Environment Id Holder Asset Center}
    {before after : CState Id Holder Asset × Lots Id Center Time} {order : Id}
    (doti : env.strategyOf order = .doti) :
    ¬ (venue base env).system.step before (.internal (.dispose order .post)) () after := by
  intro step
  obtain ⟨_, lot, next, _, _, rule, _⟩ := step
  simp only [Internal.order, Internal.action] at rule
  rw [doti] at rule
  exact doti_return_cannot_post rule

end MarketMath.Nasdaq.Equity4.CoreRouting
