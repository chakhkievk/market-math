import MarketMath.Core.StatefulVenue
import MarketMath.Markets.US.Nasdaq.Equity4.CoreRefinement
import MarketMath.Markets.US.Nasdaq.Equity4.ReserveBook
import Mathlib.Tactic.Linarith

/-! # Nasdaq Reserve Size (Rule 4703(h)) on the universal market

A reserve order is split into displayed portions and a hidden portion. The split is
venue state, so the Nasdaq venue becomes a `StatefulVenue` whose auxiliary component
is the reserve ledger: for each order, an optional `Reserve.State`.

* An external trade must debit each leg's reserve state exactly as Rule 4703(h)
  `State.executes` describes, using the venue's execution evidence (lot, selected
  portion, event id). Fill sizes are whole shares.
* A submission may open a reserve state whose pieces total the order quantity.
* A cancellation removes the reserve state.
* An internal refresh step moves shares from the hidden to a new displayed portion
  (`State.refreshes`) without any universal event.

Main result (`reserve_pieces_match_remaining`): along every history of the venue,
the displayed and hidden pieces of every tracked order always add up to that order's
remaining quantity in the universal market. Nasdaq's private split of an order
therefore never disagrees with the public universal quantity. The universal theorems
(conservation, nonnegativity, single-price bound) still hold because every history
projects to a universal one (`StatefulVenue.history_projects`).
-/

namespace MarketMath.Nasdaq.Equity4.CoreReserve

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement MarketMath.Nasdaq.Equity4.Reserve

universe u v h a

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

abbrev CState (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a) :=
  State (Sigma OrderId) Holder Asset ℚ

/-- Reserve state of every order, if it is a reserve order. -/
abbrev Ledger (OrderId : Security → Type v) := (security : Security) → OrderId security → Option Reserve.State

/-- The Rule 4703(h) book view of a ledger. The execution and refresh predicates read
only `reserveAt`. -/
def asBook (ledger : Ledger OrderId) : Reserve.Book OrderId := ⟨fun _ _ => 0, ledger⟩

/-- An internal refresh of one order. -/
abbrev Refreshing (OrderId : Security → Type v) :=
  Σ security : Security, OrderId security × PostingContext × Refresh

def UnchangedOutside (before after : Ledger OrderId) (ids : Set (Sigma OrderId)) : Prop :=
  ∀ id : Sigma OrderId, id ∉ ids → after id.1 id.2 = before id.1 id.2

/-- The reserve condition on universal events. -/
def ledgerRule (evidence : CState OrderId Holder Asset → ExecutionEvidence OrderId)
    (before : CState OrderId Holder Asset) (ledger : Ledger OrderId) :
    Core.Event (Sigma OrderId) Holder Asset ℚ → Ledger OrderId → Prop
  | .trade buyer seller _ quantity, next =>
      ∃ security, ∃ i r : OrderId security, buyer = ⟨security, i⟩ ∧ seller = ⟨security, r⟩ ∧
        ∃ shares : ℕ, quantity = shares ∧
          (evidence before).agreesWithLeg (asBook ledger) (asBook next) security i shares ∧
          (evidence before).agreesWithLeg (asBook ledger) (asBook next) security r shares ∧
          UnchangedOutside ledger next {buyer, seller}
  | .submit id terms, next =>
      (next id.1 id.2 = none ∨ ∃ opened, next id.1 id.2 = some opened ∧
        (opened.pieces.total : ℚ) = terms.quantity) ∧ UnchangedOutside ledger next {id}
  | .cancel id, next => next id.1 id.2 = none ∧ UnchangedOutside ledger next {id}
  | .reduce id _, next => ledger id.1 id.2 = none ∧ next = ledger
  | .flow _, next => next = ledger

def refreshRule (evidence : CState OrderId Holder Asset → ExecutionEvidence OrderId)
    (state : CState OrderId Holder Asset) (ledger : Ledger OrderId) :
    Refreshing OrderId → Ledger OrderId → Prop
  | ⟨security, order, context, refresh⟩, next =>
      ∃ terms old new, (evidence state).termsAt security order = some terms ∧
        ledger security order = some old ∧ next security order = some new ∧
        old.refreshes new terms context refresh ∧ UnchangedOutside ledger next {⟨security, order⟩}

/-- Nasdaq with reserve orders over a base venue (for example `CoreAuction.withCrosses`). -/
def venue (base : Venue (Sigma OrderId) Holder Asset ℚ)
    (evidence : CState OrderId Holder Asset → ExecutionEvidence OrderId) :
    StatefulVenue (Sigma OrderId) Holder Asset ℚ (Ledger OrderId) (Refreshing OrderId) where
  rule before ledger event after next := base.rule before event after ∧ ledgerRule evidence before ledger event next
  internal := refreshRule evidence

/-- Every tracked reserve order's pieces total its universal remaining quantity. -/
def Consistent (pair : CState OrderId Holder Asset × Ledger OrderId) : Prop :=
  ∀ (id : Sigma OrderId) (reserve : Reserve.State), pair.2 id.1 id.2 = some reserve →
    project pair.1 id.1 id.2 = (reserve.pieces.total : ℚ)

omit [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] in
/-- One leg of a trade keeps consistency. -/
theorem leg_consistent {evidence : ExecutionEvidence OrderId} {ledger next : Ledger OrderId}
    {security : Security} {order : OrderId security} {shares : ℕ} {projBefore projAfter : ℚ}
    (agrees : evidence.agreesWithLeg (asBook ledger) (asBook next) security order shares)
    (debit : projAfter + shares = projBefore)
    (consistent : ∀ reserve, ledger security order = some reserve → projBefore = reserve.pieces.total)
    {reserve : Reserve.State} (now : next security order = some reserve) :
    projAfter = reserve.pieces.total := by
  unfold ExecutionEvidence.agreesWithLeg at agrees
  rcases hT : evidence.termsAt security order with _ | terms
  · rw [hT] at agrees
    have : next security order = none := agrees.2
    rw [this] at now
    cases now
  · rw [hT] at agrees
    obtain ⟨_, old, new, _, seenBefore, seenAfter, _, executes⟩ := agrees
    have parent := portion_execution_debits_parent executes
    have sameNew : new = reserve := by
      have : next security order = some new := seenAfter
      rw [this] at now; exact Option.some.inj now
    subst sameNew
    have start := consistent old seenBefore
    unfold Debits at parent
    have cast : ((new.pieces.total : ℕ) : ℚ) + shares = old.pieces.total := by exact_mod_cast parent
    linarith

theorem step_preserves (base : Venue (Sigma OrderId) Holder Asset ℚ)
    (evidence : CState OrderId Holder Asset → ExecutionEvidence OrderId)
    {before after : CState OrderId Holder Asset × Ledger OrderId}
    {label : StatefulVenue.Label (Sigma OrderId) Holder Asset ℚ (Refreshing OrderId)}
    (step : (venue base evidence).system.step before label () after)
    (consistent : Consistent before) : Consistent after := by
  obtain ⟨s, l⟩ := before
  obtain ⟨s', l'⟩ := after
  cases label with
  | internal action =>
      obtain ⟨sameState, rule⟩ := step
      simp only at sameState
      subst sameState
      obtain ⟨security, order, context, refresh⟩ := action
      obtain ⟨terms, old, new, _, seenBefore, seenAfter, refreshes, outside⟩ := rule
      change l security order = some old at seenBefore
      change l' security order = some new at seenAfter
      change UnchangedOutside l l' _ at outside
      intro id reserve now
      change l' id.1 id.2 = some reserve at now
      show project s' id.1 id.2 = _
      by_cases here : id = ⟨security, order⟩
      · subst here
        change l' security order = some reserve at now
        rw [seenAfter] at now
        cases now
        show project s' security order = _
        rw [consistent ⟨security, order⟩ old seenBefore]
        exact_mod_cast (refresh_transfers_shares_preserves_rank_and_consumes_request refreshes).1.symm
      · rw [outside id here] at now
        exact consistent id reserve now
  | external event =>
      obtain ⟨core, _, rule⟩ := step
      simp only at core rule
      cases event with
      | trade buyer seller price quantity =>
          obtain ⟨security, i, r, rfl, rfl, shares, rfl, agreeI, agreeR, outside⟩ := rule
          have book := trade_projects_to_execute core (Or.inl ⟨rfl, rfl⟩)
          obtain ⟨_, _, _, _, debitI, debitR, _, unchanged⟩ := book
          change UnchangedOutside l l' _ at outside
          intro id reserve now
          change l' id.1 id.2 = some reserve at now
          show project s' id.1 id.2 = _
          by_cases isI : id = ⟨security, i⟩
          · subst isI
            exact leg_consistent agreeI
              (show project s' security i + (shares : ℚ) = project s security i from debitI)
              (fun res seen => consistent ⟨security, i⟩ res seen) now
          · by_cases isR : id = ⟨security, r⟩
            · subst isR
              exact leg_consistent agreeR
                (show project s' security r + (shares : ℚ) = project s security r from debitR)
                (fun res seen => consistent ⟨security, r⟩ res seen) now
            · have notLeg : id ∉ ({⟨security, i⟩, ⟨security, r⟩} : Set (Sigma OrderId)) := by
                simp [isI, isR]
              rw [outside id notLeg] at now
              obtain ⟨sec, o⟩ := id
              rw [unchanged sec o notLeg]
              exact consistent ⟨sec, o⟩ reserve now
      | submit id terms =>
          obtain ⟨opened, outside⟩ := rule
          obtain ⟨sec, o⟩ := id
          obtain ⟨atNew, unchanged⟩ := submit_projects core
          change UnchangedOutside l l' _ at outside
          intro other reserve now
          change l' other.1 other.2 = some reserve at now
          show project s' other.1 other.2 = _
          by_cases here : other = ⟨sec, o⟩
          · subst here
            change l' sec o = some reserve at now
            show project s' sec o = _
            rcases opened with none | ⟨posted, seen, total⟩
            · rw [none] at now; cases now
            · rw [seen] at now
              cases now
              rw [atNew, total]
          · rw [outside other here] at now
            obtain ⟨sec', o'⟩ := other
            rw [unchanged sec' o' here]
            exact consistent _ reserve now
      | cancel id =>
          obtain ⟨gone, outside⟩ := rule
          obtain ⟨sec, o⟩ := id
          obtain ⟨_, unchanged⟩ := cancel_projects core
          change l' sec o = none at gone
          change UnchangedOutside l l' _ at outside
          intro other reserve now
          change l' other.1 other.2 = some reserve at now
          show project s' other.1 other.2 = _
          by_cases here : other = ⟨sec, o⟩
          · subst here
            change l' sec o = some reserve at now
            rw [gone] at now
            cases now
          · rw [outside other here] at now
            obtain ⟨sec', o'⟩ := other
            rw [unchanged sec' o' here]
            exact consistent _ reserve now
      | reduce id amount =>
          obtain ⟨untracked, same⟩ := rule
          change l' = l at same
          obtain ⟨sec, o⟩ := id
          change l sec o = none at untracked
          obtain ⟨_, unchanged⟩ := reduce_projects core
          intro other reserve now
          change l' other.1 other.2 = some reserve at now
          rw [same] at now
          show project s' other.1 other.2 = _
          by_cases here : other = ⟨sec, o⟩
          · subst here
            change l sec o = some reserve at now
            rw [untracked] at now; cases now
          · obtain ⟨sec', o'⟩ := other
            rw [unchanged sec' o' here]
            exact consistent _ reserve now
      | flow movement =>
          change l' = l at rule
          subst rule
          intro id reserve now
          show project s' id.1 id.2 = _
          rw [flow_projects core]
          exact consistent id reserve now

/-- **Reserve pieces always match the universal remaining quantity.** -/
theorem reserve_pieces_match_remaining (base : Venue (Sigma OrderId) Holder Asset ℚ)
    (evidence : CState OrderId Holder Asset → ExecutionEvidence OrderId)
    {before after : CState OrderId Holder Asset × Ledger OrderId}
    {labels : List (StatefulVenue.Label (Sigma OrderId) Holder Asset ℚ (Refreshing OrderId) × Unit)}
    (history : (venue base evidence).system.Executes before labels after)
    (initial : Consistent before) : Consistent after :=
  StatefulVenue.invariant_of_steps _ Consistent
    (fun _ _ output _ step => by cases output; exact step_preserves base evidence step) history initial

/-- In particular hidden plus displayed shares of a tracked order equal its universal
remaining quantity at every point of the history. -/
theorem hidden_plus_displayed_eq_remaining (base : Venue (Sigma OrderId) Holder Asset ℚ)
    (evidence : CState OrderId Holder Asset → ExecutionEvidence OrderId)
    {before after : CState OrderId Holder Asset × Ledger OrderId}
    {labels : List (StatefulVenue.Label (Sigma OrderId) Holder Asset ℚ (Refreshing OrderId) × Unit)}
    (history : (venue base evidence).system.Executes before labels after)
    (initial : Consistent before) {security : Security} {order : OrderId security}
    {reserve : Reserve.State} (tracked : after.2 security order = some reserve) :
    project after.1 security order = (reserve.pieces.shownShares + reserve.pieces.hidden.shares : ℕ) :=
  reserve_pieces_match_remaining base evidence history initial ⟨security, order⟩ reserve tracked

end MarketMath.Nasdaq.Equity4.CoreReserve
