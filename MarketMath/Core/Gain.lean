import MarketMath.Core.Market
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # What can be guaranteed: gain, arbitrage and manipulation

Two measures of gain for a holder between two ledgers:

* **(L) ledger gain** (`LedgerGain`): at least as much of every asset, strictly more of one.
  No prices are involved. This is arbitrage on positions;
* **(V) valuation gain** (`ValuationGain`): marked wealth `Σ price · position` over a finite
  set of assets rises by `ε > 0` under some valuation.

A *guarantee* quantifies over a class of runs (scheduler choices, other agents' programs,
external flows): `GuaranteedLedgerGain holder runs`. Proved:

1. **Zero-sum** (`gain_is_someone_elses_loss`, `no_universal_gain`). With no external flows,
   the ledger change is balanced. A strict gain of one holder in an asset is a strict loss
   of another holder in that asset, and not all holders can (L)-gain at once.
2. **No gain without counterparties** (`inert_counterparties_ledger_fixed`). If every live
   order and every submission belongs to one holder and there are no flows, every trade
   is between that holder's own orders, and the ledger does not move at all. The universal
   market allows such trades: `Step` asks the two order ids to differ, not their owners.
   But `self_trade_movement` shows they cancel on the ledger.
3. **Progress is a hypothesis** (`idle_run_defeats_guarantee`). A class of runs that
   contains the idle run (the scheduler never lets anything happen) admits no guarantee.
   Any possibility theorem must assume fairness or a delay bound.
4. **Round trips** (`round_trip_position`). Buying `q` from one counterparty at `p₁` and
   selling `q` to another at `p₂` changes the agent's instrument by `0` and its quote asset
   by `(p₂ - p₁)·q`. Hence:
   * `quiescent_round_trip_loses`: against the resting orders of a quiescent market, the
     round trip loses at least `(ask - bid)·q > 0`;
   * `crossed_book_arbitrage`: against a crossed pair of distinct owners (bid above ask),
     buying at the ask and selling at the bid is a genuine (L)-gain of `(bid - ask)·q`.
     Such states are exactly the non-quiescent ones (`State.quiescent_iff`). Venue rules
     that freeze a crossed book (Nasdaq halts and pauses, `CoreVenue`) remove this
     opportunity. Across venues, Rule 611(b)(4) does not freeze a crossed national market
     (`Ecosystem.crossed_market_trade_allowed`).
5. **Wash trades mark the book** (`wash_trade_at_any_price`, `wash_marks_any_value`). Two
   unlimited opposing orders of one holder trade with each other at any price. The
   ledger is unchanged, but the last trade price becomes that price. Valuing by the last
   trade, the holder's marked wealth can be set to any value: a guaranteed (V)-gain at no
   (L)-cost. So valuation gain is meaningless unless own trades are excluded from the
   valuation or forbidden. `CoreWashTrades` shows that Nasdaq's AIQ rule forbids them only
   within one active AIQ group.

Fees and rebates are not part of the universal ledger. A rebate is a flow, which
measure (L) excludes by definition.
-/

namespace MarketMath.Core.Gain

universe d h a k

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k}

/-! ## The measures -/

section Measures

variable [AddCommGroup K] [PartialOrder K]

/-- (L): weakly more of every asset, strictly more of one. -/
def LedgerGain (holder : Holder) (before after : Positions Holder Asset K) : Prop :=
  (∀ asset, before asset holder ≤ after asset holder) ∧ ∃ asset, before asset holder < after asset holder

/-- Guaranteed (L)-gain over a class of runs, each a start and an end ledger. -/
def GuaranteedLedgerGain (holder : Holder) (runs : Set (Positions Holder Asset K × Positions Holder Asset K)) :
    Prop :=
  ∀ run ∈ runs, LedgerGain holder run.1 run.2

theorem idle_run_defeats_guarantee {holder : Holder}
    {runs : Set (Positions Holder Asset K × Positions Holder Asset K)} {ledger : Positions Holder Asset K}
    (idle : (ledger, ledger) ∈ runs) : ¬ GuaranteedLedgerGain holder runs := by
  intro guaranteed
  obtain ⟨_, asset, strict⟩ := guaranteed _ idle
  exact lt_irrefl _ strict

end Measures

section Valuation

variable [CommRing K] [PartialOrder K]

/-- Marked wealth over a finite set of assets. -/
def marked (assets : Finset Asset) (price : Asset → K) (ledger : Positions Holder Asset K)
    (holder : Holder) : K :=
  ∑ asset ∈ assets, price asset * ledger asset holder

/-- (V): marked wealth rises by `ε > 0`, each ledger valued at its own prices. -/
def ValuationGain (assets : Finset Asset) (priceBefore priceAfter : Asset → K) (holder : Holder)
    (before after : Positions Holder Asset K) (ε : K) : Prop :=
  0 < ε ∧ marked assets priceBefore before holder + ε ≤ marked assets priceAfter after holder

end Valuation

/-! ## Zero-sum -/

section ZeroSum

variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

omit [LinearOrder K] [IsOrderedAddMonoid K] in
theorem total_eq_sum (f : Holder →₀ K) : Positions.total f = ∑ holder ∈ f.support, f holder := by
  simp [Positions.total, Finsupp.liftAddHom_apply, Finsupp.sum]

/-- In a balanced movement, a strict gain is somebody's strict loss. -/
theorem gain_is_loss {movement : Positions Holder Asset K} (balanced : movement ∈ Positions.balanced)
    {asset : Asset} {holder : Holder} (gain : 0 < movement asset holder) :
    ∃ other, movement asset other < 0 := by
  by_contra none
  simp only [not_exists, not_lt] at none
  have zero := Positions.mem_balanced.mp balanced asset
  rw [total_eq_sum] at zero
  have member : holder ∈ (movement asset).support := Finsupp.mem_support_iff.mpr gain.ne'
  have bound := Finset.single_le_sum (fun other _ => none other) member
  rw [zero] at bound
  exact absurd bound (not_le.mpr gain)

variable [DecidableEq Id] [DecidableEq Asset]

end ZeroSum

section History

variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- With no flows, the change of the whole ledger along a universal history is balanced. -/
theorem change_balanced {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)}
    (history : (universal Id Holder Asset K).Executes before labels after)
    (noFlows : ∀ label ∈ labels, label.1.externalSupply = 0) :
    after.ledger - before.ledger ∈ Positions.balanced := by
  have same : Positions.supply after.ledger = Positions.supply before.ledger := by
    rw [State.supply_history history, List.sum_eq_zero, add_zero]
    intro value mem
    obtain ⟨label, labelMem, rfl⟩ := List.mem_map.mp mem
    exact noFlows label labelMem
  obtain ⟨movement, balanced, eq⟩ :=
    (Positions.balanced_reachable_iff_supply_eq before.ledger after.ledger).mpr same
  rw [eq, add_sub_cancel_left]
  exact balanced

/-- **Zero-sum.** A holder's strict (L)-gain is another holder's strict loss. -/
theorem gain_is_someone_elses_loss {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)}
    (history : (universal Id Holder Asset K).Executes before labels after)
    (noFlows : ∀ label ∈ labels, label.1.externalSupply = 0) {holder : Holder}
    (gain : LedgerGain holder before.ledger after.ledger) :
    ∃ asset other, after.ledger asset other < before.ledger asset other := by
  obtain ⟨_, asset, strict⟩ := gain
  obtain ⟨other, loss⟩ := gain_is_loss (change_balanced history noFlows)
    (asset := asset) (holder := holder) (by
      simp only [Pi.sub_apply, Finsupp.sub_apply]
      exact sub_pos.mpr strict)
  refine ⟨asset, other, ?_⟩
  simp only [Pi.sub_apply, Finsupp.sub_apply] at loss
  exact sub_neg.mp loss

/-- Not every holder can (L)-gain at once. -/
theorem no_universal_gain {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)}
    (history : (universal Id Holder Asset K).Executes before labels after)
    (noFlows : ∀ label ∈ labels, label.1.externalSupply = 0) [Nonempty Holder] :
    ¬ ∀ holder, LedgerGain holder before.ledger after.ledger := by
  intro all
  obtain ⟨asset, other, loss⟩ :=
    gain_is_someone_elses_loss history noFlows (all (Classical.arbitrary Holder))
  exact absurd ((all other).1 asset) (not_le.mpr loss)

/-! ## Self-trades and inert counterparties -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem self_trade_movement (trade : Trade Holder Asset K) (same : trade.buyer.owner = trade.seller.owner) :
    trade.movement = 0 := by
  simp [Trade.movement, Positions.transfer, same]

/-- Every live order belongs to `holder`. -/
def OwnedBy (holder : Holder) (state : State Id Holder Asset K) : Prop :=
  ∀ id ∈ state.live, (state.order id).owner = holder

/-- What the environment may do when counterparties are inert: submissions by `holder`
only, cancellations, reductions and trades, but no flows. -/
def InertLabel (holder : Holder) : Event Id Holder Asset K → Prop
  | .submit _ order => order.owner = holder
  | .flow _ => False
  | _ => True

omit [IsStrictOrderedRing K] in
theorem inert_step {holder : Holder} {before after : State Id Holder Asset K}
    {event : Event Id Holder Asset K} (owned : OwnedBy holder before) (inert : InertLabel holder event)
    (step : before.Step event after) : OwnedBy holder after ∧ after.ledger = before.ledger := by
  cases event with
  | submit id order =>
      obtain ⟨_, _, rfl⟩ := step
      refine ⟨fun other mem => ?_, rfl⟩
      by_cases same : other = id
      · subst same
        simp only [Function.update_self]
        exact inert
      · simp only [Finset.mem_insert, same, false_or] at mem
        simpa [Function.update_of_ne same] using owned other mem
  | cancel id =>
      obtain ⟨_, rfl⟩ := step
      exact ⟨fun other mem => owned other (Finset.mem_of_mem_erase mem), rfl⟩
  | reduce id amount =>
      obtain ⟨_, _, _, rfl⟩ := step
      exact ⟨owned, rfl⟩
  | trade buyer seller price quantity =>
      obtain ⟨buyerLive, sellerLive, _, _, rfl⟩ := step
      refine ⟨owned, ?_⟩
      show before.ledger + _ = before.ledger
      rw [self_trade_movement _ ((owned buyer buyerLive).trans (owned seller sellerLive).symm), add_zero]
  | flow movement => exact inert.elim

omit [IsStrictOrderedRing K] in
/-- **No gain without counterparties.** If every live order and every submission belongs
to `holder` and nothing flows in, the ledger never moves. -/
theorem inert_counterparties_ledger_fixed {holder : Holder} {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)}
    (history : (universal Id Holder Asset K).Executes before labels after)
    (owned : OwnedBy holder before) (inert : ∀ label ∈ labels, InertLabel holder label.1) :
    after.ledger = before.ledger := by
  induction history with
  | nil => rfl
  | cons first _ ih =>
      have ⟨nextOwned, same⟩ := inert_step owned (inert _ List.mem_cons_self) first
      rw [ih nextOwned (fun label mem => inert label (List.mem_cons_of_mem _ mem)), same]

omit [IsStrictOrderedRing K] in
theorem inert_counterparties_no_gain {holder : Holder} {before after : State Id Holder Asset K}
    {labels : List (Event Id Holder Asset K × Unit)}
    (history : (universal Id Holder Asset K).Executes before labels after)
    (owned : OwnedBy holder before) (inert : ∀ label ∈ labels, InertLabel holder label.1) (anyone : Holder) :
    ¬ LedgerGain anyone before.ledger after.ledger := by
  rw [inert_counterparties_ledger_fixed history owned inert]
  rintro ⟨_, _, strict⟩
  exact lt_irrefl _ strict

/-! ## Round trips -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem transfer_apply (asset : Asset) (source target : Holder) (amount : K) (other : Asset) (holder : Holder)
    [DecidableEq Holder] :
    Positions.transfer asset source target amount other holder =
      if other = asset then (if holder = target then amount else 0) - (if holder = source then amount else 0)
      else 0 := by
  unfold Positions.transfer
  by_cases same : other = asset
  · subst same
    simp [Finsupp.single_apply, eq_comm]
  · simp [same]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Buy `q` from one order at `p₁`, sell `q` to another at `p₂`: the agent's instrument is
unchanged and its quote asset changes by `(p₂ - p₁)·q`. -/
theorem round_trip_position [DecidableEq Holder] {agent : Holder} (buy sell : Trade Holder Asset K)
    (agentBuys : buy.buyer.owner = agent) (agentSells : sell.seller.owner = agent)
    (fromOther : buy.seller.owner ≠ agent) (toOther : sell.buyer.owner ≠ agent)
    (sameInstrument : sell.buyer.instrument = buy.buyer.instrument)
    (sameQuote : sell.buyer.quote = buy.buyer.quote) (distinctAssets : buy.buyer.instrument ≠ buy.buyer.quote)
    (sameQuantity : sell.quantity = buy.quantity) :
    (buy.movement + sell.movement) buy.buyer.instrument agent = 0 ∧
      (buy.movement + sell.movement) buy.buyer.quote agent =
        (sell.price - buy.price) * buy.quantity := by
  simp only [Trade.movement, Pi.add_apply, Finsupp.add_apply, transfer_apply, sameInstrument, sameQuote,
    sameQuantity, agentBuys, agentSells, Ne.symm fromOther, Ne.symm toOther, distinctAssets,
    Ne.symm distinctAssets, ite_true, ite_false]
  constructor <;> ring

/-- **A quiescent market charges the spread.** Against resting orders that face each
other in a quiescent state, a round trip loses at least `(ask - bid)·q`. -/
theorem quiescent_round_trip_loses {state : State Id Holder Asset K} (quiet : state.Quiescent)
    {bidId askId : Id} (activeBid : state.Active bidId) (activeAsk : state.Active askId)
    (distinct : bidId ≠ askId) (opposes : Order.Opposes (state.order bidId) (state.order askId))
    {p₁ p₂ q : K} (askAccepts : (state.order askId).Accepts p₁)
    (bidAccepts : (state.order bidId).Accepts p₂) (positive : 0 < q) :
    ∃ bid ask, bid < ask ∧ (p₂ - p₁) * q ≤ (bid - ask) * q ∧ (p₂ - p₁) * q < 0 := by
  obtain ⟨bid, ask, hb, ha, spread⟩ :=
    State.quiescent_spread quiet activeBid activeAsk distinct opposes
  have sellSide := opposes.2.1
  have buySide := opposes.1
  unfold Order.Accepts at askAccepts bidAccepts
  rw [sellSide, ha] at askAccepts
  rw [buySide, hb] at bidAccepts
  have le : (p₂ - p₁) * q ≤ (bid - ask) * q :=
    mul_le_mul_of_nonneg_right (by linarith) positive.le
  refine ⟨bid, ask, spread, le, lt_of_le_of_lt le ?_⟩
  exact mul_neg_of_neg_of_pos (by linarith) positive

/-- **Crossed books of distinct owners are arbitrage.** Buying at the ask and selling at
the bid is an (L)-gain when the bid is above the ask. -/
theorem crossed_book_arbitrage [DecidableEq Holder] {agent : Holder} (buy sell : Trade Holder Asset K)
    (agentBuys : buy.buyer.owner = agent) (agentSells : sell.seller.owner = agent)
    (fromOther : buy.seller.owner ≠ agent) (toOther : sell.buyer.owner ≠ agent)
    (sameInstrument : sell.buyer.instrument = buy.buyer.instrument)
    (sameQuote : sell.buyer.quote = buy.buyer.quote) (distinctAssets : buy.buyer.instrument ≠ buy.buyer.quote)
    (sameQuantity : sell.quantity = buy.quantity) (positive : 0 < buy.quantity)
    (crossed : buy.price < sell.price)
    (onlyThese : ∀ other, other ≠ buy.buyer.instrument → other ≠ buy.buyer.quote →
      (buy.movement + sell.movement) other agent = 0)
    (ledger : Positions Holder Asset K) :
    LedgerGain agent ledger (ledger + (buy.movement + sell.movement)) := by
  obtain ⟨instrument, quote⟩ := round_trip_position buy sell agentBuys agentSells fromOther toOther
    sameInstrument sameQuote distinctAssets sameQuantity
  have gainQuote : 0 < (buy.movement + sell.movement) buy.buyer.quote agent := by
    rw [quote]; exact mul_pos (sub_pos.mpr crossed) positive
  refine ⟨fun other => ?_, buy.buyer.quote, ?_⟩
  · change ledger other agent ≤ ledger other agent + (buy.movement + sell.movement) other agent
    by_cases i : other = buy.buyer.instrument
    · subst i; rw [instrument, add_zero]
    · by_cases qa : other = buy.buyer.quote
      · subst qa; exact le_add_of_nonneg_right gainQuote.le
      · rw [onlyThese other i qa, add_zero]
  · change ledger buy.buyer.quote agent <
      ledger buy.buyer.quote agent + (buy.movement + sell.movement) buy.buyer.quote agent
    exact lt_add_of_pos_right _ gainQuote

/-! ## Wash trades -/

/-- The price of the last trade in a history. -/
def lastTradePrice : List (Event Id Holder Asset K × Unit) → Option K
  | [] => none
  | label :: rest =>
      match lastTradePrice rest with
      | some price => some price
      | none => match label.1 with
        | .trade _ _ price _ => some price
        | _ => none

omit [IsStrictOrderedRing K] in
/-- **Wash trade.** Two unlimited opposing orders of one holder trade at any price, and
the ledger does not move. -/
theorem wash_trade_at_any_price {state : State Id Holder Asset K} {buyer seller : Id}
    (buyerLive : buyer ∈ state.live) (sellerLive : seller ∈ state.live) (distinct : buyer ≠ seller)
    (opposes : Order.Opposes (state.order buyer) (state.order seller))
    (sameOwner : (state.order buyer).owner = (state.order seller).owner)
    (buyerUnlimited : (state.order buyer).limit = none) (sellerUnlimited : (state.order seller).limit = none)
    {quantity : K} (positive : 0 < quantity) (buyerRoom : quantity ≤ state.remaining buyer)
    (sellerRoom : quantity ≤ state.remaining seller) (price : K) :
    ∃ next, state.Step (.trade buyer seller price quantity) next ∧ next.ledger = state.ledger ∧
      lastTradePrice [((.trade buyer seller price quantity : Event Id Holder Asset K), ())] = some price := by
  refine ⟨_, ⟨buyerLive, sellerLive, distinct, ⟨opposes, positive, buyerRoom, sellerRoom, ?_, ?_⟩, rfl⟩,
    ?_, rfl⟩
  · simp [State.tradeOf, Order.Accepts, buyerUnlimited]
  · simp [State.tradeOf, Order.Accepts, sellerUnlimited]
  · show state.ledger + (state.tradeOf buyer seller price quantity).movement = state.ledger
    rw [self_trade_movement _ sameOwner, add_zero]

end History

section Marking

variable [DecidableEq Id] [DecidableEq Asset] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- **Marking by the last trade is manipulable.** A holder of `x > 0` units who can wash
trade sets its marked value `x · price` to any target, with no change to its ledger. -/
theorem wash_marks_any_value {state : State Id Holder Asset K} {buyer seller : Id}
    (buyerLive : buyer ∈ state.live) (sellerLive : seller ∈ state.live) (distinct : buyer ≠ seller)
    (opposes : Order.Opposes (state.order buyer) (state.order seller))
    (sameOwner : (state.order buyer).owner = (state.order seller).owner)
    (buyerUnlimited : (state.order buyer).limit = none) (sellerUnlimited : (state.order seller).limit = none)
    {quantity : K} (positive : 0 < quantity) (buyerRoom : quantity ≤ state.remaining buyer)
    (sellerRoom : quantity ≤ state.remaining seller) {holding : K} (held : 0 < holding) (target : K) :
    ∃ price next, state.Step (.trade buyer seller price quantity) next ∧ next.ledger = state.ledger ∧
      lastTradePrice [((.trade buyer seller price quantity : Event Id Holder Asset K), ())] = some price ∧
      holding * price = target := by
  obtain ⟨next, step, ledger, last⟩ := wash_trade_at_any_price buyerLive sellerLive distinct opposes
    sameOwner buyerUnlimited sellerUnlimited positive buyerRoom sellerRoom (target / holding)
  exact ⟨target / holding, next, step, ledger, last, mul_div_cancel₀ target held.ne'⟩

end Marking

end MarketMath.Core.Gain
