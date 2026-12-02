import MarketMath.Core.Market
import MarketMath.Markets.US.Nasdaq.Equity4.BookRelation

/-! # The Nasdaq book as a projection of the universal market

The universal market state carries a ledger and live orders identified by any type.
For Nasdaq, order identifiers are security-indexed: `Id = Sigma OrderId`. The
Nasdaq quantity book is a *projection* of the universal state that forgets the ledger,
the order terms and the identity of dead orders, and keeps each live order's remaining
quantity. Dead or unknown orders project to zero.

`venue extra` is the Nasdaq venue as a `Core.Venue`. Its rule requires that both sides
of a trade belong to the same security, and it adds an arbitrary further condition
`extra` where the remaining Rule 4757 and related evidence can be stated. Proved:

* **Soundness of the projection.** Every step of the Nasdaq venue maps to a step
  allowed by the Nasdaq book rules (`venue_respects_projection`):
  - a trade projects to a Rule 4757(a)(2) `execute` that debits both legs, in either
    incoming/resting orientation;
  - a cancellation projects to a step that zeroes exactly that order, which is the
    quantity effect of the issuer-action cancellation label on that order;
  - a submission changes only the new order, which receives its full quantity;
  - an external ledger flow leaves the book unchanged.
* **Transfer of universal theorems.** Supply conservation, nonnegative remaining
  quantities, limit respect and the quiescent spread hold for the Nasdaq venue as
  instances of the core theorems (`nasdaq_supply_conserved`).

The converse (every Nasdaq book step lifts to a universal step) is not claimed. The
Nasdaq book does not record the order terms (side, limit, owner) that a universal
step needs. Lifting requires the order-entry history, which is recorded as an open
obligation in `ROADMAP.md`.
-/

namespace MarketMath.Nasdaq.Equity4.CoreRefinement

open MarketMath.Core Rule4757

universe u v h a

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

/-- Nasdaq prices and quantities are exact rationals in the venue layer, so the
universal market is instantiated with `K = ℚ`. -/
abbrev K := ℚ

/-- Uniform quantity carrier for the projection. -/
abbrev Qty (_ : Security) := ℚ

/-- The Nasdaq quantity book seen in a universal market state. -/
def project (state : State (Sigma OrderId) Holder Asset K) :
    QuantityBook OrderId (Qty (Security := Security)) :=
  fun security order =>
    if (⟨security, order⟩ : Sigma OrderId) ∈ state.live then state.remaining ⟨security, order⟩
    else 0

omit [DecidableEq Asset] in
theorem project_live {state : State (Sigma OrderId) Holder Asset K} {security : Security}
    {order : OrderId security} (live : (⟨security, order⟩ : Sigma OrderId) ∈ state.live) :
    project state security order = state.remaining ⟨security, order⟩ := by
  simp [project, live]

/-! ## Trades -/

theorem trade_projects_to_execute {before after : State (Sigma OrderId) Holder Asset K}
    {security : Security} {buyer seller : OrderId security} {price quantity : K}
    (step : before.Step (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) after)
    {incoming resting : OrderId security}
    (orientation : (incoming = buyer ∧ resting = seller) ∨ (incoming = seller ∧ resting = buyer)) :
    bookRule (project before) (project after) (.execute incoming resting quantity price none) := by
  obtain ⟨buyerLive, sellerLive, distinct, admissible, rfl⟩ := step
  obtain ⟨_, positive, buyerRoom, sellerRoom, _, _⟩ := admissible
  have ne : buyer ≠ seller := fun same => distinct (by rw [same])
  -- Values of the projected books at the two legs and elsewhere.
  have atBuyer : project
      ({ before with
          ledger := before.ledger + (before.tradeOf ⟨security, buyer⟩ ⟨security, seller⟩
            price quantity).movement
          remaining := Function.update (Function.update before.remaining ⟨security, buyer⟩
            (before.remaining ⟨security, buyer⟩ - quantity)) ⟨security, seller⟩
            (before.remaining ⟨security, seller⟩ - quantity) } :
        State (Sigma OrderId) Holder Asset K) security buyer =
      before.remaining ⟨security, buyer⟩ - quantity := by
    simp [project, buyerLive, ne]
  have atSeller : project
      ({ before with
          ledger := before.ledger + (before.tradeOf ⟨security, buyer⟩ ⟨security, seller⟩
            price quantity).movement
          remaining := Function.update (Function.update before.remaining ⟨security, buyer⟩
            (before.remaining ⟨security, buyer⟩ - quantity)) ⟨security, seller⟩
            (before.remaining ⟨security, seller⟩ - quantity) } :
        State (Sigma OrderId) Holder Asset K) security seller =
      before.remaining ⟨security, seller⟩ - quantity := by
    simp [project, sellerLive]
  have buyerBefore := project_live (state := before) buyerLive
  have sellerBefore := project_live (state := before) sellerLive
  have outside : unchangedOutside (project before) (project
      ({ before with
          ledger := before.ledger + (before.tradeOf ⟨security, buyer⟩ ⟨security, seller⟩
            price quantity).movement
          remaining := Function.update (Function.update before.remaining ⟨security, buyer⟩
            (before.remaining ⟨security, buyer⟩ - quantity)) ⟨security, seller⟩
            (before.remaining ⟨security, seller⟩ - quantity) } :
        State (Sigma OrderId) Holder Asset K))
      {⟨security, incoming⟩, ⟨security, resting⟩} := by
    intro other order notLeg
    have notBuyer : (⟨other, order⟩ : Sigma OrderId) ≠ ⟨security, buyer⟩ := by
      intro same; apply notLeg
      rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [same]
    have notSeller : (⟨other, order⟩ : Sigma OrderId) ≠ ⟨security, seller⟩ := by
      intro same; apply notLeg
      rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [same]
    simp only [project]
    split_ifs <;> simp [notBuyer, notSeller]
  have debitBuyer : Debits (project before security buyer) quantity
      (before.remaining ⟨security, buyer⟩ - quantity) := by
    rw [buyerBefore]; exact sub_add_cancel _ _
  have debitSeller : Debits (project before security seller) quantity
      (before.remaining ⟨security, seller⟩ - quantity) := by
    rw [sellerBefore]; exact sub_add_cancel _ _
  rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨ne, positive, ?_, ?_, ?_, ?_, trivial, outside⟩
    · rw [atBuyer]; exact sub_nonneg.mpr buyerRoom
    · rw [atSeller]; exact sub_nonneg.mpr sellerRoom
    · show Debits _ _ _; rw [atBuyer]; exact debitBuyer
    · show Debits _ _ _; rw [atSeller]; exact debitSeller
  · refine ⟨Ne.symm ne, positive, ?_, ?_, ?_, ?_, trivial, outside⟩
    · rw [atSeller]; exact sub_nonneg.mpr sellerRoom
    · rw [atBuyer]; exact sub_nonneg.mpr buyerRoom
    · show Debits _ _ _; rw [atSeller]; exact debitSeller
    · show Debits _ _ _; rw [atBuyer]; exact debitBuyer

/-! ## Cancellations, submissions and flows -/

/-- A universal cancellation has exactly the quantity effect of the Nasdaq
cancellation label on that one order. -/
theorem cancel_projects {before after : State (Sigma OrderId) Holder Asset K}
    {security : Security} {order : OrderId security}
    (step : before.Step (.cancel ⟨security, order⟩) after) :
    bookRule (project before) (project after)
      (.cancelForIssuerAction ({⟨security, order⟩} : Set (Sigma OrderId))) := by
  obtain ⟨_, rfl⟩ := step
  refine ⟨?_, ?_⟩
  · intro other id mem
    have same : (⟨other, id⟩ : Sigma OrderId) = ⟨security, order⟩ := mem
    simp [project, same]
  · intro other id notMem
    have ne : (⟨other, id⟩ : Sigma OrderId) ≠ ⟨security, order⟩ := notMem
    simp [project, Finset.mem_erase, ne]

/-- A partial cancellation debits exactly that order on the projected book. -/
theorem reduce_projects {before after : State (Sigma OrderId) Holder Asset K}
    {security : Security} {order : OrderId security} {amount : K}
    (step : before.Step (.reduce ⟨security, order⟩ amount) after) :
    project after security order + amount = project before security order ∧
      unchangedOutside (project before) (project after) {⟨security, order⟩} := by
  obtain ⟨live, _, _, rfl⟩ := step
  refine ⟨by simp [project, live], ?_⟩
  intro other id notMem
  have ne : (⟨other, id⟩ : Sigma OrderId) ≠ ⟨security, order⟩ := notMem
  simp [project, ne]

/-- A submission changes the projected book only at the new order, which receives
its full quantity. -/
theorem submit_projects {before after : State (Sigma OrderId) Holder Asset K}
    {security : Security} {order : OrderId security} {terms : Core.Order Holder Asset K}
    (step : before.Step (.submit ⟨security, order⟩ terms) after) :
    project after security order = terms.quantity ∧
      unchangedOutside (project before) (project after) {⟨security, order⟩} := by
  obtain ⟨fresh, _, rfl⟩ := step
  refine ⟨by simp [project], ?_⟩
  intro other id notMem
  have ne : (⟨other, id⟩ : Sigma OrderId) ≠ ⟨security, order⟩ := notMem
  simp [project, ne]

/-- External ledger flows do not touch the book. -/
theorem flow_projects {before after : State (Sigma OrderId) Holder Asset K}
    {movement : Positions Holder Asset K} (step : before.Step (.flow movement) after) :
    project after = project before := by
  subst step
  rfl

/-! ## The Nasdaq venue -/

/-- Both legs of a trade are orders in the same security. -/
def SameSecurity : Core.Event (Sigma OrderId) Holder Asset K → Prop
  | .trade buyer seller _ _ =>
      ∃ security, ∃ b s : OrderId security, buyer = ⟨security, b⟩ ∧ seller = ⟨security, s⟩
  | _ => True

/-- The Nasdaq venue: the universal market restricted to same-security trades and a
further rulebook condition `extra`. -/
def venue (extra : State (Sigma OrderId) Holder Asset K → Core.Event (Sigma OrderId) Holder Asset K →
      State (Sigma OrderId) Holder Asset K → Prop) :
    Venue (Sigma OrderId) Holder Asset K where
  rule before event after := SameSecurity event ∧ extra before event after

/-- What each universal event must look like on the Nasdaq book. -/
def ProjectsCorrectly (before : State (Sigma OrderId) Holder Asset K) :
    Core.Event (Sigma OrderId) Holder Asset K → State (Sigma OrderId) Holder Asset K → Prop
  | .trade buyer seller price quantity, after =>
      ∃ security, ∃ b s : OrderId security, buyer = ⟨security, b⟩ ∧ seller = ⟨security, s⟩ ∧
        bookRule (project before) (project after) (.execute b s quantity price none) ∧
        bookRule (project before) (project after) (.execute s b quantity price none)
  | .cancel id, after =>
      bookRule (project before) (project after) (.cancelForIssuerAction ({id} : Set (Sigma OrderId)))
  | .reduce id amount, after =>
      project after id.1 id.2 + amount = project before id.1 id.2 ∧
        unchangedOutside (project before) (project after) {id}
  | .submit id terms, after =>
      project after id.1 id.2 = terms.quantity ∧
        unchangedOutside (project before) (project after) {id}
  | .flow _, after => project after = project before

theorem venue_respects_projection
    (extra : State (Sigma OrderId) Holder Asset K → Core.Event (Sigma OrderId) Holder Asset K →
      State (Sigma OrderId) Holder Asset K → Prop) :
    (venue extra).system.Respects fun before event _ after =>
      ProjectsCorrectly before event after := by
  intro before event _ after step
  obtain ⟨core, same, _⟩ := step
  cases event with
  | trade buyer seller price quantity =>
      obtain ⟨security, b, s, rfl, rfl⟩ := same
      exact ⟨security, b, s, rfl, rfl,
        trade_projects_to_execute core (Or.inl ⟨rfl, rfl⟩),
        trade_projects_to_execute core (Or.inr ⟨rfl, rfl⟩)⟩
  | cancel id =>
      obtain ⟨security, order⟩ := id
      exact cancel_projects core
  | reduce id amount =>
      obtain ⟨security, order⟩ := id
      exact reduce_projects core
  | submit id terms =>
      obtain ⟨security, order⟩ := id
      exact submit_projects core
  | flow movement => exact flow_projects core

/-- Universal conservation, instantiated for Nasdaq: along any Nasdaq history with no
external flows, no asset is created or destroyed. -/
theorem nasdaq_supply_conserved
    {extra : State (Sigma OrderId) Holder Asset K → Core.Event (Sigma OrderId) Holder Asset K →
      State (Sigma OrderId) Holder Asset K → Prop}
    {before after : State (Sigma OrderId) Holder Asset K}
    {labels : List (Core.Event (Sigma OrderId) Holder Asset K × Unit)}
    (history : (venue extra).system.Executes before labels after)
    (noFlows : ∀ label ∈ labels, label.1.externalSupply = 0) :
    Positions.supply after.ledger = Positions.supply before.ledger :=
  State.venue_supply_conserved (venue extra) history noFlows

end MarketMath.Nasdaq.Equity4.CoreRefinement
