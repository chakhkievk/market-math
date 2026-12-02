import MarketMath.Core.Market
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Single-price batches: the auction volume bound

An auction is not a new primitive of the universal market. A cross is a finite run of
ordinary trades that all happen at one price. This file proves that such a run can
never exceed demand or supply at that price, where both are computed from the state:

* `demandAt state x c p`: total remaining quantity of live buy orders for instrument `x`
  against quote asset `c` that accept price `p`;
* `offerAt state x c p`: the same for sell orders.

`single_price_volume_le`: from a state with nonnegative remaining quantities, any
history consisting only of trades in `(x, c)` at price `p` has total quantity at most
`demandAt … p` and at most `offerAt … p`. The proof is an exact accounting identity:
each trade lowers demand and offer at `p` by exactly its quantity
(`demand_after_trades`).

So the classical "executable volume is at most min(demand, supply)" is a theorem about
the universal market, valid on every venue.
-/

namespace MarketMath.Core

universe d h a k

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k}
variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [LinearOrder K]

namespace State

open Classical in
/-- Live buy interest in `(instrument, quote)` that accepts `price`. -/
noncomputable def buyersAt (state : State Id Holder Asset K) (instrument quote : Asset)
    (price : K) : Finset Id :=
  state.live.filter fun id =>
    (state.order id).side = .buy ∧ (state.order id).instrument = instrument ∧
      (state.order id).quote = quote ∧ (state.order id).Accepts price

open Classical in
/-- Live sell interest in `(instrument, quote)` that accepts `price`. -/
noncomputable def sellersAt (state : State Id Holder Asset K) (instrument quote : Asset)
    (price : K) : Finset Id :=
  state.live.filter fun id =>
    (state.order id).side = .sell ∧ (state.order id).instrument = instrument ∧
      (state.order id).quote = quote ∧ (state.order id).Accepts price

noncomputable def demandAt (state : State Id Holder Asset K) (instrument quote : Asset)
    (price : K) : K :=
  ∑ id ∈ state.buyersAt instrument quote price, state.remaining id

noncomputable def offerAt (state : State Id Holder Asset K) (instrument quote : Asset)
    (price : K) : K :=
  ∑ id ∈ state.sellersAt instrument quote price, state.remaining id

end State

/-- Total traded quantity in a list of labels. -/
def tradeVolume : List (Event Id Holder Asset K × Unit) → K
  | [] => 0
  | (.trade _ _ _ quantity, _) :: rest => quantity + tradeVolume rest
  | _ :: rest => tradeVolume rest

/-- A label is a trade in `(instrument, quote)` at `price`, judged by the order terms
`terms`. -/
def SinglePriceTrade (terms : Id → Order Holder Asset K) (instrument quote : Asset) (price : K)
    (label : Event Id Holder Asset K × Unit) : Prop :=
  ∃ buyer seller quantity, label.1 = .trade buyer seller price quantity ∧
    (terms buyer).instrument = instrument ∧ (terms buyer).quote = quote

omit [DecidableEq Asset] [LinearOrder K] in
theorem sum_update_update_left {T : Finset Id} {f : Id → K} {i j : Id} {vi vj : K}
    (hi : i ∈ T) (hj : j ∉ T) :
    ∑ x ∈ T, Function.update (Function.update f i vi) j vj x = ∑ x ∈ T, f x - f i + vi := by
  have outer : ∑ x ∈ T, Function.update (Function.update f i vi) j vj x =
      ∑ x ∈ T, Function.update f i vi x :=
    Finset.sum_congr rfl fun x hx =>
      Function.update_of_ne (fun same => hj (by subst same; exact hx)) _ _
  rw [outer, Finset.sum_update_of_mem hi, Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase T f hi]
  abel

omit [DecidableEq Asset] [LinearOrder K] in
theorem sum_update_update_right {T : Finset Id} {f : Id → K} {i j : Id} {vi vj : K}
    (hi : i ∉ T) (hj : j ∈ T) :
    ∑ x ∈ T, Function.update (Function.update f i vi) j vj x = ∑ x ∈ T, f x - f j + vj := by
  rw [Finset.sum_update_of_mem hj, ← Finset.add_sum_erase T f hj,
    ← Finset.sdiff_singleton_eq_erase]
  have inner : ∑ x ∈ T \ {j}, Function.update f i vi x = ∑ x ∈ T \ {j}, f x :=
    Finset.sum_congr rfl fun x hx =>
      Function.update_of_ne (fun same => hi (by subst same; exact (Finset.mem_sdiff.mp hx).1)) _ _
  rw [inner]
  abel

namespace State

/-- One trade at `price` lowers both demand and offer at `price` by its quantity and
leaves order terms and the live set unchanged. -/
theorem trade_step_accounting {before after : State Id Holder Asset K}
    {buyer seller : Id} {price quantity : K} {instrument quote : Asset}
    (step : before.Step (.trade buyer seller price quantity) after)
    (inInstrument : (before.order buyer).instrument = instrument)
    (inQuote : (before.order buyer).quote = quote) :
    after.order = before.order ∧ after.live = before.live ∧
      after.demandAt instrument quote price + quantity = before.demandAt instrument quote price ∧
      after.offerAt instrument quote price + quantity = before.offerAt instrument quote price := by
  obtain ⟨buyerLive, sellerLive, _, admissible, rfl⟩ := step
  obtain ⟨⟨buys, sells, sameInstrument, sameQuote⟩, _, _, _, buyerAccepts, sellerAccepts⟩ :=
    admissible
  simp only [tradeOf] at buys sells sameInstrument sameQuote buyerAccepts sellerAccepts
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have buyerIn : buyer ∈ before.buyersAt instrument quote price := by
      simp [buyersAt, buyerLive, buys, inInstrument, inQuote, buyerAccepts]
    have sellerOut : seller ∉ before.buyersAt instrument quote price := by
      simp [buyersAt, sells]
    simp only [demandAt, buyersAt] at buyerIn sellerOut ⊢
    rw [sum_update_update_left buyerIn sellerOut]
    abel
  · have sellerIn : seller ∈ before.sellersAt instrument quote price := by
      simp [sellersAt, sellerLive, sells, ← sameInstrument, ← sameQuote, inInstrument, inQuote,
        sellerAccepts]
    have buyerOut : buyer ∉ before.sellersAt instrument quote price := by
      simp [sellersAt, buys]
    simp only [offerAt, sellersAt] at sellerIn buyerOut ⊢
    rw [sum_update_update_right buyerOut sellerIn]
    abel

/-- The exact accounting identity along a single-price history. -/
theorem demand_after_trades {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)} {instrument quote : Asset} {price : K}
    (history : (universal Id Holder Asset K).Executes before labels after)
    (single : ∀ label ∈ labels, SinglePriceTrade before.order instrument quote price label) :
    after.demandAt instrument quote price + tradeVolume labels =
        before.demandAt instrument quote price ∧
      after.offerAt instrument quote price + tradeVolume labels =
        before.offerAt instrument quote price := by
  induction history with
  | nil state => simp [tradeVolume]
  | @cons before next after event _ rest first _ ih =>
      obtain ⟨buyer, seller, quantity, isTrade, inInstrument, inQuote⟩ :=
        single (event, ()) List.mem_cons_self
      simp only at isTrade
      subst isTrade
      obtain ⟨sameOrder, _, demandStep, offerStep⟩ :=
        trade_step_accounting first inInstrument inQuote
      have restSingle : ∀ label ∈ rest, SinglePriceTrade next.order instrument quote price label := by
        intro label mem
        rw [sameOrder]
        exact single label (List.mem_cons_of_mem _ mem)
      obtain ⟨demandRest, offerRest⟩ := ih restSingle
      simp only [tradeVolume]
      constructor
      · rw [← demandStep, ← demandRest]; abel
      · rw [← offerStep, ← offerRest]; abel

theorem executes_reaches {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)}
    (history : (universal Id Holder Asset K).Executes before labels after) :
    (universal Id Holder Asset K).Reaches before after := by
  induction history with
  | nil state => exact Relation.ReflTransGen.refl
  | cons first _ ih => exact Relation.ReflTransGen.head ⟨_, _, first⟩ ih

variable [IsStrictOrderedRing K]

omit [DecidableEq Id] in
open Classical in
theorem demandAt_nonneg {state : State Id Holder Asset K} (wf : state.WellFormed)
    (instrument quote : Asset) (price : K) : 0 ≤ state.demandAt instrument quote price :=
  Finset.sum_nonneg fun id mem => wf id (Finset.mem_filter.mp mem).1

omit [DecidableEq Id] in
open Classical in
theorem offerAt_nonneg {state : State Id Holder Asset K} (wf : state.WellFormed)
    (instrument quote : Asset) (price : K) : 0 ≤ state.offerAt instrument quote price :=
  Finset.sum_nonneg fun id mem => wf id (Finset.mem_filter.mp mem).1

/-- **Auction volume bound.** Any run of trades at one price executes at most the demand
and at most the offer available at that price at the start. -/
theorem single_price_volume_le {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)} {instrument quote : Asset} {price : K}
    (history : (universal Id Holder Asset K).Executes before labels after)
    (wf : before.WellFormed)
    (single : ∀ label ∈ labels, SinglePriceTrade before.order instrument quote price label) :
    tradeVolume labels ≤ before.demandAt instrument quote price ∧
      tradeVolume labels ≤ before.offerAt instrument quote price := by
  have wfAfter := wellFormed_reaches (executes_reaches history) wf
  obtain ⟨demand, offer⟩ := demand_after_trades history single
  constructor
  · rw [← demand]
    exact le_add_of_nonneg_left (demandAt_nonneg wfAfter _ _ _)
  · rw [← offer]
    exact le_add_of_nonneg_left (offerAt_nonneg wfAfter _ _ _)

/-- The same bound on any venue. -/
theorem venue_single_price_volume_le (venue : Venue Id Holder Asset K)
    {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)} {instrument quote : Asset} {price : K}
    (history : venue.system.Executes before labels after) (wf : before.WellFormed)
    (single : ∀ label ∈ labels, SinglePriceTrade before.order instrument quote price label) :
    tradeVolume labels ≤ before.demandAt instrument quote price ∧
      tradeVolume labels ≤ before.offerAt instrument quote price :=
  single_price_volume_le (Venue.history_is_universal venue history) wf single

end State
end MarketMath.Core
