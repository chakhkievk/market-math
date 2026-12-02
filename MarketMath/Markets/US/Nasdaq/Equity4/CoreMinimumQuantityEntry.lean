import MarketMath.Markets.US.Nasdaq.Equity4.CoreMinimumQuantity
import Mathlib.Tactic.Linarith

/-! # Minimum Quantity entry runs on the universal market

At entry, a Minimum Quantity order executes against a certified list of allocations
(`MinimumQuantity.Allocation`: resting order, shares, price), and then its residual is
disposed of. Here the allocations execute one after another as ordinary universal trades:

* `allocations_execute`: from a state where the incoming order and each (distinct)
  resting order are live, face each other and accept the allocation price, with enough
  remaining quantity, the allocations are a universal history. Afterwards the incoming
  order is lower by exactly the filled shares, each resting order by its shares, and
  nothing else changes;
* `entry_realises_certified_residual`: for a certified entry run, the incoming order's
  universal remaining quantity after its allocations is exactly the planned residual
  `run.result.scan.remaining` of Rule 4703(e).

A cancelling disposition is then one universal cancel, and a posting disposition leaves
the order live.
-/

namespace MarketMath.Nasdaq.Equity4.CoreMinimumQuantityEntry

open MarketMath.Core MarketMath.Nasdaq.Equity4.MinimumQuantity

universe u v h a

variable {Id : Type u} {Holder : Type h} {Asset : Type a}
variable [DecidableEq Id] [DecidableEq Asset]

abbrev QState (Id : Type u) (Holder : Type h) (Asset : Type a) := State Id Holder Asset ℚ

/-- The universal label of one allocation, oriented by the incoming side. -/
def allocationLabel (incomingBuys : Bool) (incoming : Id) (fill : Allocation Id) :
    Event Id Holder Asset ℚ × Unit :=
  (if incomingBuys then .trade incoming fill.resting fill.price fill.shares
    else .trade fill.resting incoming fill.price fill.shares, ())

/-- The buyer and seller of an allocation. -/
def legs (incomingBuys : Bool) (incoming : Id) (fill : Allocation Id) : Id × Id :=
  if incomingBuys then (incoming, fill.resting) else (fill.resting, incoming)

/-- Whether the incoming order buys. -/
def isBuy : Rule4757.Side → Bool
  | .buy => true
  | .sell => false

/-- What one allocation needs in the universal state. -/
def Faces (state : QState Id Holder Asset) (incomingBuys : Bool) (incoming : Id)
    (fill : Allocation Id) : Prop :=
  0 < fill.shares ∧ fill.resting ∈ state.live ∧ fill.resting ≠ incoming ∧
    Order.Opposes (state.order (legs incomingBuys incoming fill).1)
      (state.order (legs incomingBuys incoming fill).2) ∧
    (state.order (legs incomingBuys incoming fill).1).Accepts fill.price ∧
    (state.order (legs incomingBuys incoming fill).2).Accepts fill.price ∧
    (fill.shares : ℚ) ≤ state.remaining fill.resting

set_option linter.unusedSimpArgs false in
theorem allocations_execute (incomingBuys : Bool) (incoming : Id) :
    ∀ (fills : List (Allocation Id)) (state : QState Id Holder Asset),
      (fills.map (·.resting)).Nodup → incoming ∈ state.live →
      (filledShares fills : ℚ) ≤ state.remaining incoming →
      (∀ fill ∈ fills, Faces state incomingBuys incoming fill) →
      ∃ after, (universal Id Holder Asset ℚ).Executes state
          (fills.map (allocationLabel incomingBuys incoming)) after ∧
        after.live = state.live ∧ after.order = state.order ∧
        after.remaining incoming = state.remaining incoming - filledShares fills ∧
        (∀ fill ∈ fills, after.remaining fill.resting = state.remaining fill.resting - fill.shares) ∧
        (∀ id, id ≠ incoming → (∀ fill ∈ fills, id ≠ fill.resting) →
          after.remaining id = state.remaining id)
  | [], state, _, _, _, _ =>
      ⟨state, .nil _, rfl, rfl, by simp [filledShares], by simp, fun _ _ _ => rfl⟩
  | fill :: rest, state, nodup, live, room, faces => by
      rw [List.map_cons, List.nodup_cons] at nodup
      obtain ⟨notInRest, restNodup⟩ := nodup
      obtain ⟨positive, restingLive, distinct, opposes, buyerAccepts, sellerAccepts, restingRoom⟩ :=
        faces fill List.mem_cons_self
      have shares : (filledShares (fill :: rest) : ℚ) = fill.shares + filledShares rest := by
        simp [filledShares]
      have restShares : (0 : ℚ) ≤ filledShares rest := by positivity
      set b := (legs incomingBuys incoming fill).1
      set s := (legs incomingBuys incoming fill).2
      let next : QState Id Holder Asset :=
        { state with
          ledger := state.ledger + (state.tradeOf b s fill.price fill.shares).movement
          remaining := Function.update (Function.update state.remaining b (state.remaining b - fill.shares))
            s (state.remaining s - fill.shares) }
      have legsCases : (b = incoming ∧ s = fill.resting) ∨ (b = fill.resting ∧ s = incoming) := by
        simp only [b, s, legs]; cases incomingBuys <;> simp
      have step : state.Step (.trade b s fill.price fill.shares) next := by
        refine ⟨?_, ?_, ?_, ⟨opposes, show (0 : ℚ) < (fill.shares : ℚ) by exact_mod_cast positive, ?_, ?_,
          buyerAccepts, sellerAccepts⟩, rfl⟩
        · rcases legsCases with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb] <;> assumption
        · rcases legsCases with ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs] <;> assumption
        · rcases legsCases with ⟨hb, hs⟩ | ⟨hb, hs⟩ <;> rw [hb, hs]
          · exact Ne.symm distinct
          · exact distinct
        · show (fill.shares : ℚ) ≤ state.remaining b
          rcases legsCases with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb]
          · linarith
          · exact restingRoom
        · show (fill.shares : ℚ) ≤ state.remaining s
          rcases legsCases with ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs]
          · exact restingRoom
          · linarith
      -- Values after the first allocation.
      have atIncoming : next.remaining incoming = state.remaining incoming - fill.shares := by
        rcases legsCases with ⟨hb, hs⟩ | ⟨hb, hs⟩
        · simp [next, hb, hs, Function.update_apply, Ne.symm distinct]
        · simp [next, hb, hs, Function.update_apply]
      have atResting : next.remaining fill.resting = state.remaining fill.resting - fill.shares := by
        rcases legsCases with ⟨hb, hs⟩ | ⟨hb, hs⟩
        · simp [next, hb, hs, Function.update_apply]
        · simp [next, hb, hs, Function.update_apply, distinct]
      have elsewhere : ∀ id, id ≠ incoming → id ≠ fill.resting → next.remaining id = state.remaining id := by
        intro id h₁ h₂
        rcases legsCases with ⟨hb, hs⟩ | ⟨hb, hs⟩ <;> simp [next, hb, hs, Function.update_apply, h₁, h₂]
      have restFaces : ∀ f ∈ rest, Faces next incomingBuys incoming f := by
        intro f mem
        obtain ⟨p, l, d, o, ba, sa, r⟩ := faces f (List.mem_cons_of_mem _ mem)
        have fNe : f.resting ≠ fill.resting := fun same => notInRest (same ▸ List.mem_map_of_mem mem)
        refine ⟨p, l, d, o, ba, sa, ?_⟩
        show (f.shares : ℚ) ≤ next.remaining f.resting
        rw [elsewhere f.resting d fNe]
        exact r
      obtain ⟨after, history, alive, aorder, ainc, arest, aelse⟩ :=
        allocations_execute incomingBuys incoming rest next restNodup live
          (by rw [atIncoming]; linarith) restFaces
      have label : allocationLabel incomingBuys incoming fill =
          ((.trade b s fill.price fill.shares : Event Id Holder Asset ℚ), ()) := by
        simp only [allocationLabel, b, s, legs]; cases incomingBuys <;> rfl
      refine ⟨after, ?_, alive, aorder, ?_, ?_, ?_⟩
      · rw [List.map_cons, label]
        exact .cons step history
      · rw [ainc, atIncoming, shares]; ring
      · intro f mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [aelse f.resting distinct (fun g gmem same => notInRest (same ▸ List.mem_map_of_mem gmem)),
            atResting]
        · have fNe : f.resting ≠ fill.resting := fun same => notInRest (same ▸ List.mem_map_of_mem mem)
          rw [arest f mem, elsewhere f.resting (faces f (List.mem_cons_of_mem _ mem)).2.2.1 fNe]
      · intro id hinc hfills
        rw [aelse id hinc (fun f mem => hfills f (List.mem_cons_of_mem _ mem)),
          elsewhere id hinc (hfills fill List.mem_cons_self)]

/-- **The certified residual is the universal residual.** -/
theorem entry_realises_certified_residual {Input : Type*} (run : EntryRun Id Input) (incoming : Id)
    (state : QState Id Holder Asset) (live : incoming ∈ state.live)
    (initial : state.remaining incoming = run.request.quantity)
    (nodup : (run.result.scan.fills.map (·.resting)).Nodup)
    (faces : ∀ fill ∈ run.result.scan.fills, Faces state (isBuy run.request.side) incoming fill) :
    ∃ after, (universal Id Holder Asset ℚ).Executes state
        (run.result.scan.fills.map (allocationLabel (isBuy run.request.side) incoming)) after ∧
      after.remaining incoming = run.result.scan.remaining := by
  have conserve : filledShares run.result.scan.fills + run.result.scan.remaining = run.request.quantity :=
    plan_conserves_initial_quantity ..
  obtain ⟨after, history, _, _, residual, _, _⟩ :=
    allocations_execute (isBuy run.request.side) incoming run.result.scan.fills state nodup live
      (by rw [initial]; exact_mod_cast (Nat.le.intro conserve)) faces
  refine ⟨after, history, ?_⟩
  rw [residual, initial]
  have : (run.request.quantity : ℚ) = filledShares run.result.scan.fills + run.result.scan.remaining := by
    exact_mod_cast conserve.symm
  rw [this]
  ring

end MarketMath.Nasdaq.Equity4.CoreMinimumQuantityEntry
