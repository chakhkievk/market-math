import MarketMath.Markets.US.Nasdaq.Equity4.CoreAuction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A Nasdaq cross executes exactly its run's fills

`CoreAuction` only says that each trade during a cross is a piece of some fill. This
file proves the converse and the exact accounting.

Given a valid run whose fill legs are live, oppose each other and accept the selected
price in the universal state, and whose per-order allocations do not exceed remaining
quantities, executing the fills one after another as universal trades:

* is a history of the Nasdaq venue (`cross_realises_run_exactly`);
* debits every order of the security by exactly its Rule 4753 allocation
  `sharesAllocatedTo` and leaves every other security untouched. This is the rational
  form of the Nasdaq `allocationDebitsBook` book step;
* has total volume equal to the run's `pairedShares`, which is therefore at most the
  universal demand and offer at the selected price (`run_volume_le_demand_and_offer`).

The cross input must stay fixed while the run executes: `crossIn` must return the run at
every state with the same live set and order terms. Trades never change those two
components (`trade_step_accounting`).
-/

namespace MarketMath.Nasdaq.Equity4.CoreCrossExecution

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement MarketMath.Nasdaq.Equity4.CoreVenue
open MarketMath.Nasdaq.Equity4.CoreAuction MarketMath.Nasdaq.Equity4.Auction

universe u v h a d

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable {Day : Type d}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

/-- The universal labels of a list of fills at one price. -/
def fillLabels (security : Security) (price : ℚ) :
    List (Fill (OrderId security)) → List (CEvent OrderId Holder Asset × Unit)
  | [] => []
  | fill :: rest =>
      (.trade ⟨security, fill.buyOrder⟩ ⟨security, fill.sellOrder⟩ price (fill.shares : ℚ), ()) ::
        fillLabels security price rest

omit [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset] in
theorem tradeVolume_fillLabels (security : Security) (price : ℚ)
    (fills : List (Fill (OrderId security))) :
    tradeVolume (fillLabels (Holder := Holder) (Asset := Asset) security price fills) =
      (pairedShares fills : ℚ) := by
  induction fills with
  | nil => simp [fillLabels, tradeVolume, pairedShares]
  | cons fill rest ih => simp [fillLabels, tradeVolume, pairedShares, ih]

omit [DecidableEq Security] [DecidableEq Asset] in
theorem allocated_pos_has_leg {security : Security} {order : OrderId security} :
    ∀ {fills : List (Fill (OrderId security))}, 0 < sharesAllocatedTo order fills →
      ∃ fill ∈ fills, fill.buyOrder = order ∨ fill.sellOrder = order
  | [], positive => by simp [sharesAllocatedTo] at positive
  | fill :: rest, positive => by
      by_cases here : fill.buyOrder = order ∨ fill.sellOrder = order
      · exact ⟨fill, List.mem_cons_self, here⟩
      · have zero : fill.sharesFor order = 0 := by
          simp only [Fill.sharesFor]
          obtain ⟨nb, ns⟩ := not_or.mp here
          simp [nb, ns]
        simp only [sharesAllocatedTo, zero, zero_add] at positive
        obtain ⟨other, mem, leg⟩ := allocated_pos_has_leg positive
        exact ⟨other, List.mem_cons_of_mem _ mem, leg⟩

/-- Conditions on the universal state for the run's fills to be executable. -/
structure Executable (before : CState OrderId Holder Asset) (security : Security)
    (run : Run (OrderId security)) : Prop where
  valid : run.valid
  buyLive : ∀ fill ∈ run.fills, (⟨security, fill.buyOrder⟩ : Sigma OrderId) ∈ before.live
  sellLive : ∀ fill ∈ run.fills, (⟨security, fill.sellOrder⟩ : Sigma OrderId) ∈ before.live
  opposes : ∀ fill ∈ run.fills,
    Core.Order.Opposes (before.order ⟨security, fill.buyOrder⟩) (before.order ⟨security, fill.sellOrder⟩)
  buyAccepts : ∀ fill ∈ run.fills, (before.order ⟨security, fill.buyOrder⟩).Accepts run.selectedPrice
  sellAccepts : ∀ fill ∈ run.fills, (before.order ⟨security, fill.sellOrder⟩).Accepts run.selectedPrice
  room : ∀ order, 0 < sharesAllocatedTo order run.fills →
    (sharesAllocatedTo order run.fills : ℚ) ≤ before.remaining ⟨security, order⟩

/-- The universal state after one fill. -/
noncomputable def afterFill (state : CState OrderId Holder Asset) (security : Security) (price : ℚ)
    (fill : Fill (OrderId security)) : CState OrderId Holder Asset :=
  { state with
    ledger := state.ledger + (state.tradeOf ⟨security, fill.buyOrder⟩ ⟨security, fill.sellOrder⟩
      price (fill.shares : ℚ)).movement
    remaining := Function.update
      (Function.update state.remaining ⟨security, fill.buyOrder⟩
        (state.remaining ⟨security, fill.buyOrder⟩ - fill.shares))
      ⟨security, fill.sellOrder⟩ (state.remaining ⟨security, fill.sellOrder⟩ - fill.shares) }

theorem afterFill_remaining_same (state : CState OrderId Holder Asset) {security : Security}
    (price : ℚ) {fill : Fill (OrderId security)} (distinct : fill.buyOrder ≠ fill.sellOrder)
    (order : OrderId security) :
    (afterFill state security price fill).remaining ⟨security, order⟩ + (fill.sharesFor order : ℚ) =
      state.remaining ⟨security, order⟩ := by
  by_cases hs : order = fill.sellOrder
  · subst hs
    have hb : fill.buyOrder ≠ fill.sellOrder := distinct
    simp only [afterFill, Fill.sharesFor, Function.update_self, hb, ite_false]
    simp
  · by_cases hb : order = fill.buyOrder
    · subst hb
      have hs' : fill.sellOrder ≠ fill.buyOrder := Ne.symm distinct
      have key : (⟨security, fill.buyOrder⟩ : Sigma OrderId) ≠ ⟨security, fill.sellOrder⟩ :=
        fun same => distinct (eq_of_heq (Sigma.mk.inj_iff.mp same).2)
      simp only [afterFill, Fill.sharesFor, Function.update_of_ne key, Function.update_self,
        hs', ite_false]
      simp
    · have k1 : (⟨security, order⟩ : Sigma OrderId) ≠ ⟨security, fill.sellOrder⟩ :=
        fun same => hs (eq_of_heq (Sigma.mk.inj_iff.mp same).2)
      have k2 : (⟨security, order⟩ : Sigma OrderId) ≠ ⟨security, fill.buyOrder⟩ :=
        fun same => hb (eq_of_heq (Sigma.mk.inj_iff.mp same).2)
      simp only [afterFill, Fill.sharesFor, Function.update_of_ne k1, Function.update_of_ne k2,
        Ne.symm hs, Ne.symm hb, ite_false]
      simp

theorem afterFill_remaining_other (state : CState OrderId Holder Asset) {security : Security}
    (price : ℚ) (fill : Fill (OrderId security)) {id : Sigma OrderId} (other : id.1 ≠ security) :
    (afterFill state security price fill).remaining id = state.remaining id := by
  have nb : id ≠ ⟨security, fill.buyOrder⟩ := fun same => other (by rw [same])
  have ns : id ≠ ⟨security, fill.sellOrder⟩ := fun same => other (by rw [same])
  simp [afterFill, nb, ns]

/-- The core induction: a suffix of the run's fills executes from any state that agrees
with `before` on live orders and terms and has room for the suffix's allocations. -/
theorem fills_execute (env : AuctionEnvironment OrderId Holder Asset Day)
    {before : CState OrderId Holder Asset} {security : Security} {run : Run (OrderId security)}
    (exec : Executable before security run)
    (stable : ∀ state : CState OrderId Holder Asset, state.live = before.live →
      state.order = before.order → env.crossIn state security = some run) :
    ∀ (fills : List (Fill (OrderId security))), (∀ fill ∈ fills, fill ∈ run.fills) →
      ∀ (state : CState OrderId Holder Asset), state.live = before.live → state.order = before.order →
        (∀ order, 0 < sharesAllocatedTo order fills →
          (sharesAllocatedTo order fills : ℚ) ≤ state.remaining ⟨security, order⟩) →
        ∃ after, (withCrosses env).system.Executes state
            (fillLabels security run.selectedPrice fills) after ∧
          after.live = before.live ∧ after.order = before.order ∧
          (∀ order, after.remaining ⟨security, order⟩ + (sharesAllocatedTo order fills : ℚ) =
            state.remaining ⟨security, order⟩) ∧
          (∀ id : Sigma OrderId, id.1 ≠ security → after.remaining id = state.remaining id)
  | [], _, state, hlive, horder, _ =>
      ⟨state, .nil state, hlive, horder, fun _ => by simp [sharesAllocatedTo], fun _ _ => rfl⟩
  | fill :: rest, sub, state, hlive, horder, room => by
      have mem : fill ∈ run.fills := sub fill List.mem_cons_self
      have fillValid := every_cross_fill_respects_selected_price_and_pair_classes exec.valid mem
      have distinct : fill.buyOrder ≠ fill.sellOrder := valid_fill_has_distinct_orders fillValid
      have positive : (0 : ℚ) < fill.shares := by exact_mod_cast fillValid.1
      have legRoom : ∀ order, order = fill.buyOrder ∨ order = fill.sellOrder →
          (fill.shares : ℚ) ≤ state.remaining ⟨security, order⟩ := by
        intro order leg
        have share : fill.shares ≤ fill.sharesFor order := by
          rcases leg with rfl | rfl <;> simp [Fill.sharesFor]
        have pos : 0 < sharesAllocatedTo order (fill :: rest) := by
          have := fillValid.1
          simp only [sharesAllocatedTo]; omega
        have bound := room order pos
        simp only [sharesAllocatedTo, Nat.cast_add] at bound
        have : (fill.shares : ℚ) ≤ fill.sharesFor order := by exact_mod_cast share
        have : (0 : ℚ) ≤ sharesAllocatedTo order rest := by positivity
        linarith
      -- The first trade is a step of the Nasdaq venue.
      have step : (withCrosses env).system.step state
          (.trade ⟨security, fill.buyOrder⟩ ⟨security, fill.sellOrder⟩ run.selectedPrice fill.shares)
          () (afterFill state security run.selectedPrice fill) := by
        refine ⟨⟨hlive ▸ exec.buyLive fill mem, hlive ▸ exec.sellLive fill mem,
          fun same => distinct (eq_of_heq (Sigma.mk.inj_iff.mp same).2), ?_, rfl⟩,
          ⟨security, _, _, rfl, rfl⟩, security, _, _, rfl, rfl, ?_⟩
        · refine ⟨?_, positive, legRoom _ (Or.inl rfl), legRoom _ (Or.inr rfl), ?_, ?_⟩ <;>
            simp only [State.tradeOf, horder]
          · exact exec.opposes fill mem
          · exact exec.buyAccepts fill mem
          · exact exec.sellAccepts fill mem
        · unfold PhaseEvidence
          rw [stable state hlive horder]
          exact ⟨exec.valid, rfl, fill, mem, rfl, rfl, le_refl _⟩
      -- Room for the rest after the first fill.
      have roomRest : ∀ order, 0 < sharesAllocatedTo order rest →
          (sharesAllocatedTo order rest : ℚ) ≤
            (afterFill state security run.selectedPrice fill).remaining ⟨security, order⟩ := by
        intro order pos
        have same := afterFill_remaining_same state run.selectedPrice distinct order
        have pos' : 0 < sharesAllocatedTo order (fill :: rest) := by
          simp only [sharesAllocatedTo]; omega
        have bound := room order pos'
        simp only [sharesAllocatedTo, Nat.cast_add] at bound
        linarith
      obtain ⟨after, history, alive, aorder, accounting, others⟩ :=
        fills_execute env exec stable rest (fun f m => sub f (List.mem_cons_of_mem _ m))
          (afterFill state security run.selectedPrice fill) hlive horder roomRest
      refine ⟨after, .cons step history, alive, aorder, ?_, ?_⟩
      · intro order
        have same := afterFill_remaining_same state run.selectedPrice distinct order
        have rest' := accounting order
        simp only [sharesAllocatedTo, Nat.cast_add]
        linarith
      · intro id other
        rw [others id other, afterFill_remaining_other state run.selectedPrice fill other]

/-- **Exact execution of a Nasdaq cross.** The run's fills execute on the Nasdaq venue.
On the projected Rule 4757 book every order of the security is debited by exactly its
allocation, other securities are untouched, and the traded volume equals the run's
paired shares. -/
theorem cross_realises_run_exactly (env : AuctionEnvironment OrderId Holder Asset Day)
    {before : CState OrderId Holder Asset} {security : Security} {run : Run (OrderId security)}
    (exec : Executable before security run)
    (stable : ∀ state : CState OrderId Holder Asset, state.live = before.live →
      state.order = before.order → env.crossIn state security = some run) :
    ∃ after, (withCrosses env).system.Executes before
        (fillLabels security run.selectedPrice run.fills) after ∧
      (∀ order, project after security order + (sharesAllocatedTo order run.fills : ℚ) =
        project before security order) ∧
      unchangedOutside (project before) (project after) {key : Sigma OrderId | key.1 = security} ∧
      tradeVolume (fillLabels (Holder := Holder) (Asset := Asset) security run.selectedPrice run.fills) =
        (pairedShares run.fills : ℚ) := by
  obtain ⟨after, history, alive, _, accounting, others⟩ :=
    fills_execute env exec stable run.fills (fun _ m => m) before rfl rfl exec.room
  refine ⟨after, history, ?_, ?_, tradeVolume_fillLabels _ _ _⟩
  · intro order
    by_cases live : (⟨security, order⟩ : Sigma OrderId) ∈ before.live
    · simp only [project, alive, live, ite_true]
      exact accounting order
    · have zero : sharesAllocatedTo order run.fills = 0 := by
        by_contra nonzero
        obtain ⟨fill, mem, leg⟩ := allocated_pos_has_leg (Nat.pos_of_ne_zero nonzero)
        rcases leg with rfl | rfl
        · exact live (exec.buyLive fill mem)
        · exact live (exec.sellLive fill mem)
      simp [project, alive, live, zero]
  · intro other order notMem
    have ne : (⟨other, order⟩ : Sigma OrderId).1 ≠ security := notMem
    simp only [project, alive]
    rw [others _ ne]

/-- The volume Nasdaq allocates in a cross is bounded by universal demand and offer at
the selected price. -/
theorem run_volume_le_demand_and_offer (env : AuctionEnvironment OrderId Holder Asset Day)
    {before : CState OrderId Holder Asset} {security : Security} {run : Run (OrderId security)}
    (exec : Executable before security run)
    (stable : ∀ state : CState OrderId Holder Asset, state.live = before.live →
      state.order = before.order → env.crossIn state security = some run)
    (wf : before.WellFormed) {instrument quote : Asset}
    (inMarket : ∀ fill ∈ run.fills, (before.order ⟨security, fill.buyOrder⟩).instrument = instrument ∧
      (before.order ⟨security, fill.buyOrder⟩).quote = quote) :
    (pairedShares run.fills : ℚ) ≤ before.demandAt instrument quote run.selectedPrice ∧
      (pairedShares run.fills : ℚ) ≤ before.offerAt instrument quote run.selectedPrice := by
  obtain ⟨after, history, _, _, volume⟩ := cross_realises_run_exactly env exec stable
  rw [← volume]
  apply State.venue_single_price_volume_le (withCrosses env) history wf
  intro label mem
  have labelsAreFills : ∀ (fills : List (Fill (OrderId security))), (∀ f ∈ fills, f ∈ run.fills) →
      ∀ label ∈ fillLabels (Holder := Holder) (Asset := Asset) security run.selectedPrice fills,
        SinglePriceTrade before.order instrument quote run.selectedPrice label := by
    intro fills sub
    induction fills with
    | nil => simp [fillLabels]
    | cons fill rest ih =>
        intro label mem
        simp only [fillLabels, List.mem_cons] at mem
        rcases mem with rfl | mem
        · obtain ⟨inst, quo⟩ := inMarket fill (sub fill List.mem_cons_self)
          exact ⟨_, _, _, rfl, inst, quo⟩
        · exact ih (fun f m => sub f (List.mem_cons_of_mem _ m)) label mem
  exact labelsAreFills run.fills (fun _ m => m) label mem

end MarketMath.Nasdaq.Equity4.CoreCrossExecution
