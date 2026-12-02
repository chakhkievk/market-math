import MarketMath.Core.Trade
import MarketMath.Composition.Restriction

/-! # The market as a mathematical object

A market is a labelled transition system on states made of

* a ledger of signed positions (`Positions`),
* a finite set of live order identifiers, each with its order and remaining quantity.

The order book is not a separate primitive. The bids and offers for an instrument are
the live orders on each side, and best prices, spreads and depth are functions of the
state.

Events are of two kinds.

* **External** events enter the open system from outside: order submission,
  cancellation, partial cancellation (`reduce`) and ledger flows (issuance, redemption, deposits, withdrawals, dividends,
  fees paid to outside parties, corporate actions). No law is imposed on when or
  whether they happen.
* **Internal** events are trades. The universal market allows exactly the admissible
  trades and nothing else.

A concrete venue is the universal market *restricted* by its rulebook
(`Venue.system`). Every theorem proved for the universal market about what holds along
*every* history therefore holds on every venue (`Venue.history_is_universal`).

Results in this file:

* `supply_step` / `supply_history`: along any history, every asset's supply changes
  by exactly the external flows. Trading conserves supply.
* `wellFormed_reaches`: remaining quantities never become negative.
* `quiescent_iff`: no trade is possible iff no pair of active opposing orders crosses.
* `quiescent_spread`: in a quiescent state every active bid and offer on the same
  instrument are limited and the bid is strictly below the offer. The positive spread is
  a consequence of the rules, not an assumption.
-/

namespace MarketMath.Core

universe d h a k

structure State (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k)
    [AddCommGroup K] where
  ledger : Positions Holder Asset K
  live : Finset Id
  order : Id → Order Holder Asset K
  remaining : Id → K

inductive Event (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k)
    [AddCommGroup K]
  | submit (id : Id) (order : Order Holder Asset K)
  | cancel (id : Id)
  /-- Partial cancellation: lower an order's remaining quantity without removing it. -/
  | reduce (id : Id) (amount : K)
  | trade (buyer seller : Id) (price quantity : K)
  | flow (movement : Positions Holder Asset K)

namespace Event

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k} [AddCommGroup K]

/-- The supply that an event brings into the market from outside. -/
noncomputable def externalSupply : Event Id Holder Asset K → Asset → K
  | .flow movement => Positions.supply movement
  | _ => 0

def IsExternal : Event Id Holder Asset K → Prop
  | .trade .. => False
  | _ => True

end Event

namespace State

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k}
variable [DecidableEq Id] [DecidableEq Asset] [CommRing K]

def tradeOf (state : State Id Holder Asset K) (buyer seller : Id) (price quantity : K) :
    Trade Holder Asset K :=
  ⟨state.order buyer, state.order seller, price, quantity⟩

variable [PartialOrder K]

/-- The universal transition relation. -/
def Step (state : State Id Holder Asset K) : Event Id Holder Asset K →
    State Id Holder Asset K → Prop
  | .submit id order, next =>
      id ∉ state.live ∧ 0 < order.quantity ∧
        next = { state with
          live := insert id state.live
          order := Function.update state.order id order
          remaining := Function.update state.remaining id order.quantity }
  | .cancel id, next =>
      id ∈ state.live ∧ next = { state with live := state.live.erase id }
  | .reduce id amount, next =>
      id ∈ state.live ∧ 0 < amount ∧ amount ≤ state.remaining id ∧
        next = { state with remaining := Function.update state.remaining id (state.remaining id - amount) }
  | .trade buyer seller price quantity, next =>
      buyer ∈ state.live ∧ seller ∈ state.live ∧ buyer ≠ seller ∧
        (state.tradeOf buyer seller price quantity).Admissible
          (state.remaining buyer) (state.remaining seller) ∧
        next = { state with
          ledger := state.ledger + (state.tradeOf buyer seller price quantity).movement
          remaining := Function.update
            (Function.update state.remaining buyer (state.remaining buyer - quantity))
            seller (state.remaining seller - quantity) }
  | .flow movement, next => next = { state with ledger := state.ledger + movement }

/-- An order is active when it is live and has a positive remaining quantity. -/
def Active (state : State Id Holder Asset K) (id : Id) : Prop :=
  id ∈ state.live ∧ 0 < state.remaining id

end State

/-- The universal market as an open system. Inputs are events; there is no separate
output, so the output type is `Unit`. -/
def universal (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k)
    [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K] :
    OpenSystem (State Id Holder Asset K) (Event Id Holder Asset K) Unit where
  step before event _ after := before.Step event after

/-- A venue is a rulebook: a further condition on each universal step. -/
structure Venue (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k)
    [AddCommGroup K] where
  rule : State Id Holder Asset K → Event Id Holder Asset K → State Id Holder Asset K → Prop

namespace Venue

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k}
variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K]

def system (venue : Venue Id Holder Asset K) :
    OpenSystem (State Id Holder Asset K) (Event Id Holder Asset K) Unit :=
  (universal Id Holder Asset K).restrict fun before event _ after => venue.rule before event after

/-- Every venue history is a history of the universal market. -/
theorem history_is_universal (venue : Venue Id Holder Asset K)
    {before after : State Id Holder Asset K} {labels : List (Event Id Holder Asset K × Unit)}
    (history : venue.system.Executes before labels after) :
    (universal Id Holder Asset K).Executes before labels after :=
  OpenSystem.restrict_preserves_labelled_history _ _ history

end Venue

namespace State

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k}
variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K]

/-! ## Conservation -/

theorem supply_step {before after : State Id Holder Asset K} {event : Event Id Holder Asset K}
    (step : before.Step event after) :
    Positions.supply after.ledger = Positions.supply before.ledger + event.externalSupply := by
  cases event with
  | submit id order =>
      obtain ⟨_, _, rfl⟩ := step
      simp [Event.externalSupply]
  | cancel id =>
      obtain ⟨_, rfl⟩ := step
      simp [Event.externalSupply]
  | reduce id amount =>
      obtain ⟨_, _, _, rfl⟩ := step
      simp [Event.externalSupply]
  | trade buyer seller price quantity =>
      obtain ⟨_, _, _, _, rfl⟩ := step
      simp only [Event.externalSupply, add_zero]
      exact Trade.supply_unchanged _ _
  | flow movement =>
      subst step
      simp [Event.externalSupply, Positions.supply_after]

/-- Along any finite history, supply changes by exactly the sum of external flows. -/
theorem supply_history {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)}
    (history : (universal Id Holder Asset K).Executes before labels after) :
    Positions.supply after.ledger =
      Positions.supply before.ledger + (labels.map fun label => label.1.externalSupply).sum := by
  induction history with
  | nil state => simp
  | cons first _ ih =>
      rw [ih, supply_step first, List.map_cons, List.sum_cons, add_assoc]

/-- Conservation on any venue: with no external flows, no asset is created or destroyed. -/
theorem venue_supply_conserved (venue : Venue Id Holder Asset K)
    {before after : State Id Holder Asset K} {labels : List (Event Id Holder Asset K × Unit)}
    (history : venue.system.Executes before labels after)
    (noFlows : ∀ label ∈ labels, label.1.externalSupply = 0) :
    Positions.supply after.ledger = Positions.supply before.ledger := by
  rw [supply_history (Venue.history_is_universal venue history)]
  rw [List.sum_eq_zero, add_zero]
  intro value mem
  obtain ⟨label, labelMem, rfl⟩ := List.mem_map.mp mem
  exact noFlows label labelMem

/-! ## Quantity invariant -/

def WellFormed (state : State Id Holder Asset K) : Prop :=
  ∀ id ∈ state.live, 0 ≤ state.remaining id

theorem wellFormed_step [IsOrderedAddMonoid K] {before after : State Id Holder Asset K}
    {event : Event Id Holder Asset K}
    (step : before.Step event after) (wf : before.WellFormed) : after.WellFormed := by
  cases event with
  | submit id order =>
      obtain ⟨_, positive, rfl⟩ := step
      intro other mem
      by_cases same : other = id
      · subst same; simp [positive.le]
      · simp only [Finset.mem_insert, same, false_or] at mem
        simp [Function.update, same, wf other mem]
  | cancel id =>
      obtain ⟨_, rfl⟩ := step
      intro other mem
      exact wf other (Finset.mem_of_mem_erase mem)
  | reduce id amount =>
      obtain ⟨_, _, room, rfl⟩ := step
      intro other mem
      by_cases same : other = id
      · subst same; simp [sub_nonneg.mpr room]
      · simp [Function.update, same, wf other mem]
  | trade buyer seller price quantity =>
      obtain ⟨_, _, distinct, admissible, rfl⟩ := step
      obtain ⟨_, _, buyerRoom, sellerRoom, _, _⟩ := admissible
      intro other mem
      simp only [Function.update]
      split_ifs with isSeller isBuyer
      · subst isSeller; exact sub_nonneg.mpr sellerRoom
      · subst isBuyer; exact sub_nonneg.mpr buyerRoom
      · exact wf other mem
  | flow movement =>
      subst step
      exact wf

theorem wellFormed_reaches [IsOrderedAddMonoid K] {before after : State Id Holder Asset K}
    (reach : (universal Id Holder Asset K).Reaches before after) (wf : before.WellFormed) :
    after.WellFormed :=
  OpenSystem.invariant_of_reaches _ WellFormed
    (fun _ _ _ _ step => wellFormed_step step) reach wf

/-! ## Quiescence and the spread -/

/-- No trade is possible in the universal market. -/
def Quiescent (state : State Id Holder Asset K) : Prop :=
  ∀ buyer seller price quantity next,
    ¬ state.Step (.trade buyer seller price quantity) next

end State

namespace State

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k}
variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [LinearOrder K]

theorem quiescent_iff (state : State Id Holder Asset K) :
    state.Quiescent ↔
      ∀ buyer seller, state.Active buyer → state.Active seller → buyer ≠ seller →
        Order.Opposes (state.order buyer) (state.order seller) →
          ¬ (state.order buyer).Crosses (state.order seller) := by
  constructor
  · intro quiet buyer seller activeBuyer activeSeller distinct opposes crosses
    obtain ⟨price, buyerAccepts, sellerAccepts⟩ :=
      (Order.exists_common_price_iff_crosses _ _ opposes.1 opposes.2.1).mpr crosses
    let quantity := min (state.remaining buyer) (state.remaining seller)
    apply quiet buyer seller price quantity
    refine ⟨activeBuyer.1, activeSeller.1, distinct,
      ⟨opposes, lt_min activeBuyer.2 activeSeller.2, min_le_left _ _, min_le_right _ _,
        buyerAccepts, sellerAccepts⟩, rfl⟩
  · intro never buyer seller price quantity next step
    obtain ⟨buyerLive, sellerLive, distinct, admissible, _⟩ := step
    obtain ⟨opposes, positive, buyerRoom, sellerRoom, _, _⟩ := id admissible
    exact never buyer seller ⟨buyerLive, positive.trans_le buyerRoom⟩
      ⟨sellerLive, positive.trans_le sellerRoom⟩ distinct opposes
      (Trade.admissible_crosses admissible)

/-- In a quiescent market every active bid and offer facing each other are limited and
the bid limit is strictly below the offer limit. -/
theorem quiescent_spread {state : State Id Holder Asset K} (quiet : state.Quiescent)
    {buyer seller : Id} (activeBuyer : state.Active buyer) (activeSeller : state.Active seller)
    (distinct : buyer ≠ seller) (opposes : Order.Opposes (state.order buyer) (state.order seller)) :
    ∃ bid ask, (state.order buyer).limit = some bid ∧ (state.order seller).limit = some ask ∧
      bid < ask := by
  have never := (quiescent_iff state).mp quiet buyer seller activeBuyer activeSeller distinct opposes
  unfold Order.Crosses at never
  cases hb : (state.order buyer).limit with
  | none => simp [hb] at never
  | some bid =>
      cases ha : (state.order seller).limit with
      | none => simp [hb, ha] at never
      | some ask =>
          simp only [hb, ha, not_le] at never
          exact ⟨bid, ask, rfl, rfl, never⟩

end State
end MarketMath.Core
