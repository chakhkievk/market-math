import MarketMath.Examples.CoreClosure
import MarketMath.Markets.US.Nasdaq.Equity4.CoreMinimumQuantityEntry

/-! # Witnesses for the intermarket sweep, novation and Minimum Quantity entry

1. **Intermarket sweep.** In the national market of `CoreClosure` (protected bid 10 at
   venue 0, protected offer 9 at venue 1), a trade at venue 2 is admitted through the
   sweep exception alone once both protected quotations are being swept. It is also
   admitted through the crossed-market exception (`CoreClosure`).
2. **Novation.** A seller-to-buyer delivery obligation is split into two legs through a
   central counterparty. The settlement layer accepts the split.
3. **Minimum Quantity entry.** One allocation of an incoming buy against a resting sell
   executes as a universal trade.
-/

namespace MarketMath.Examples.GapWitnesses

open MarketMath.Core MarketMath.Examples.Core MarketMath.Examples.CoreClosure

/-! ## Intermarket sweep -/

def sweptNational : Ecosystem ℕ ℕ ℕ ℚ ℕ :=
  ⟨fun id => if id ≤ 1 then id else 2, fun _ => anyVenue, fun _ id => id ≤ 1, fun _ _ id => id ≤ 1⟩

theorem sweep_allows_trading_through :
    ∃ next, sweptNational.toVenue.system.step market (.trade 2 3 (39 / 4) 5) () next := by
  obtain ⟨next, step⟩ := universal_would_trade
  refine ⟨next, step, rfl, trivial, Or.inr ?_⟩
  intro id _ elsewhere isProtected _ _ _ _
  exact Or.inr isProtected

/-! ## Novation -/

/-- Delivery of three shares (asset `0`) from holder `1` to holder `0`. -/
noncomputable def delivery : Positions ℕ ℕ ℚ := Positions.transfer 0 1 0 3

/-- Through the central counterparty `9`. -/
noncomputable def throughCCP : List (Settlement.Obligation ℕ ℕ ℚ) :=
  [⟨Positions.transfer 0 1 9 3, 1⟩, ⟨Positions.transfer 0 9 0 3, 1⟩]

theorem novation_split_accepted :
    Settlement.internalRule market ⟨0, [⟨delivery, 1⟩]⟩ (.split 0 throughCCP) ⟨0, throughCCP⟩ := by
  refine ⟨⟨delivery, 1⟩, rfl, ?_, ?_, rfl, rfl⟩
  · simp only [throughCCP, delivery, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (Settlement.transfer_through 0 1 0 9 3).symm
  · intro part mem
    simp only [throughCCP, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact Positions.transfer_balanced _ _ _ _

theorem ccp_flat_in_witness : delivery 0 9 = 0 :=
  Settlement.ccp_is_flat 0 1 0 9 3 (by decide) (by decide) 0

/-! ## Minimum Quantity entry -/

open MarketMath.Nasdaq.Equity4.MinimumQuantity MarketMath.Nasdaq.Equity4.CoreMinimumQuantityEntry

def oneFill : Allocation ℕ := ⟨1, 3, 19 / 2⟩

theorem minimum_quantity_allocation_executes :
    ∃ after, (universal ℕ ℕ ℕ ℚ).Executes afterAsk [allocationLabel true 0 oneFill] after ∧
      after.remaining 0 = afterAsk.remaining 0 - 3 := by
  obtain ⟨after, history, _, _, residual, _, _⟩ :=
    allocations_execute (Holder := ℕ) (Asset := ℕ) true 0 [oneFill] afterAsk (by simp [oneFill])
      (by simp [afterAsk, afterBid]) (by norm_num [filledShares, oneFill, afterAsk, afterBid, empty])
      (by
        intro fill mem
        simp only [List.mem_singleton] at mem
        subst mem
        refine ⟨by norm_num [oneFill], by simp [oneFill, afterAsk, afterBid], by decide,
          ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩ <;>
          norm_num [legs, oneFill, afterAsk, afterBid, empty, bid, ask, Order.Accepts])
  refine ⟨after, by simpa using history, ?_⟩
  rw [residual]
  norm_num [filledShares, oneFill]

end MarketMath.Examples.GapWitnesses
