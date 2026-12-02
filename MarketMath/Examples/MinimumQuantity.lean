import MarketMath.Examples.ReserveOrders
import MarketMath.Markets.US.Nasdaq.Equity4.MinimumQuantityBook

namespace MarketMath.Examples.MinimumQuantity

open Nasdaq.Equity4 Nasdaq.Equity4.MinimumQuantity Rule4757 US.RegNMS

private abbrev OrderId (_ : Unit) := Fin 4
private abbrev Quantities := BookQty OrderId

private def first : Contra (Fin 4) := ⟨1, ⟨11, .displayed, 1⟩, 500, 11⟩
private def blocker : Contra (Fin 4) := ⟨2, ⟨11, .displayed, 2⟩, 200, 11⟩
private def last : Contra (Fin 4) := ⟨3, ⟨11, .displayed, 3⟩, 500, 11⟩
private def queue := [first, blocker, last]

private def firstFill : Allocation (Fin 4) := ⟨1, 500, 11⟩
private def middleFill : Allocation (Fin 4) := ⟨2, 200, 11⟩
private def lastFill : Allocation (Fin 4) := ⟨3, 500, 11⟩

theorem individual_execution_stops_at_the_middle_order_and_cancels_the_remainder :
    plan .perOrder .buy .marketHoursDay 500 1500 queue none =
      ⟨⟨[firstFill], 1000, some 2⟩, .cancel⟩ := by
  decide +kernel

theorem aggregate_execution_takes_all_three_orders_and_keeps_three_hundred_hidden :
    plan .aggregate .buy .marketHoursDay 500 1500 queue none =
      ⟨⟨[firstFill, middleFill, lastFill], 300, none⟩, .postHidden⟩ ∧
      residualMinimum 500 300 = 300 := by
  decide +kernel

theorem initial_small_head_keeps_deeper_qualifying_orders_unexecuted :
    plan .perOrder .buy .marketHoursDay 500 1500 [blocker, last] none =
      ⟨⟨[], 1500, some 2⟩, .needsDisposition⟩ := by
  decide +kernel

private def lowAsk : LockingInterest := ⟨1099 / 100, 200⟩
private def highAsk : LockingInterest := ⟨11, 300⟩
private def lock : RepriceEvidence := ⟨11, [lowAsk, highAsk], lowAsk, 1 / 100, lowAsk.price⟩

private def smallAsks : List (Contra (Fin 4)) :=
  [⟨1, ⟨lowAsk.price, .displayed, 1⟩, lowAsk.shares, lowAsk.price⟩,
   ⟨2, ⟨highAsk.price, .displayed, 2⟩, highAsk.shares, highAsk.price⟩]

theorem all_small_locking_asks_reprice_the_bid_to_ten_ninety_eight :
    lock.valid .buy 500 .beforeAmendment ∧
      plan .perOrder .buy .marketHoursDay 500 1000 smallAsks (some lock) =
        ⟨⟨[], 1000, some 1⟩, .repriceHidden (1098 / 100)⟩ := by
  refine ⟨⟨by simp [lock], ?_, ?_⟩, by decide +kernel⟩
  · intro item present
    change item ∈ [lowAsk, highAsk] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;>
      unfold locksAt betterPrice contraSide lock lowAsk highAsk <;> decide +kernel
  · change (1 / 100 : Rat) = TickSchedule.beforeAmendment.increment (1099 / 100)
    exact (penny_schedule_at_or_above_dollar (by decide +kernel)).symm

private def request : EntryRequest := ⟨.shares100, .ouch, .perOrder, .buy, 1500, 500, false, .marketHoursDay, none⟩

theorem protocol_rounding_and_display_mark_are_effective_before_execution :
    permittedMinimum .shares100 .ouch 140 = some 140 ∧
      permittedMinimum .shares100 .flite 140 = some 140 ∧
      permittedMinimum .shares100 .rash 140 = some 100 ∧
      permittedMinimum .shares100 .fix 99 = none ∧
      ({ request with displayMarked := true } : EntryRequest).effectiveTimeInForce = .immediateOrCancel := by
  decide +kernel

private def run : EntryRun (Fin 4) Unit := ⟨request, 500, queue, none, true, True, True, [((), firstFill)]⟩

private def units : SecurityUnits := ⟨some .shares100, .beforeAmendment, True, fun _ => False, fun _ => True⟩

private def post : PostEvidence := ⟨fun _ => False, false⟩
private def bookCore : Core OrderId Unit := ⟨fun _ _ _ _ => True⟩

private def balances (incoming firstOrder : Nat) : Quantities :=
  fun _ order => if order = 0 then incoming else if order = 1 then firstOrder else
    if order = 2 then 200 else 500

private theorem queueValid : PriorityQueue .sell queue := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro item present
    change item ∈ [first, blocker, last] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl <;> decide
  · simp [queue, first, blocker, last, ordinaryPrecedes, betterPrice]

theorem minimum_entry_trace_preserves_the_fill_before_cancellation :
    run.agreesWithBook (security := ()) 0 bookCore units post (balances 1500 500) (balances 0 0) := by
  refine ⟨rfl, ⟨by decide, rfl, trivial⟩, rfl, rfl, trivial, queueValid, ?_, rfl, ?_, ?_,
    balances 1000 0, ?_, ?_⟩
  · change (Mode.perOrder = .perOrder ∧ run.result.scan.fills = [] ∧
      run.result.disposition = .postHidden) → ¬ True
    intro wouldPost _
    have known : run.result.scan.fills = [firstFill] := by decide +kernel
    rw [known] at wouldPost
    cases wouldPost.2.1
  · intro item present
    change item ∈ [first, blocker, last] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
  · refine .cons ⟨trivial, ?_⟩ (.nil _)
    refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, trivial, ?_⟩
    intro security order unaffected
    cases security
    have notIncoming : order ≠ 0 := by
      rintro rfl
      exact unaffected (Or.inl rfl)
    have notFirst : order ≠ 1 := by
      rintro rfl
      exact unaffected (Or.inr rfl)
    simp [balances, notIncoming, notFirst]
  · change settles (security := ()) 0 (balances 1000 0) (balances 0 0) post .cancel
    refine ⟨rfl, ?_⟩
    intro security order unaffected
    cases security
    have notIncoming : order ≠ 0 := by
      rintro rfl
      exact unaffected rfl
    simp [balances, notIncoming]

theorem midp_return_cancels_when_the_ordinary_threshold_would_reduce :
    MIDP.returnPermits .marketHoursDay 500 300 False .cancel ∧
      ¬ MIDP.returnPermits .marketHoursDay 500 300 True .post ∧
      MIDP.returnPermits .marketHoursDay 500 500 True .post := by
  unfold MIDP.returnPermits
  decide +kernel

private def etcBuy : ETC.Interest := ⟨.etc, 1000, some 500, 57601⟩
private def etcSmall : ETC.Interest := ⟨.etc, 300, none, 57602⟩
private def etcLarge : ETC.Interest := ⟨.eligibleLOC, 500, none, 57603⟩
private def etcSession : ExtendedClose.SessionEvidence := ⟨True, True, False, 11, 57600, false⟩
private def etcQuotes : ExtendedClose.QuoteEvidence := ⟨none, none, none, none, none⟩

theorem etc_minimum_is_excluded_from_imbalance_and_can_match_one_sufficient_order :
    ETC.imbalanceContribution etcBuy = 0 ∧
      ¬ ETC.permitsExecution etcSession etcQuotes 57605 11 etcBuy etcSmall 300 ∧
      ETC.permitsExecution etcSession etcQuotes 57605 11 etcBuy etcLarge 500 := by
  refine ⟨rfl, ETC.etc_does_not_aggregate_small_contra_orders rfl (by decide), ?_⟩
  have active : etcSession.activeAt 57605 := by
    refine ⟨trivial, trivial, id, ?_, ?_⟩ <;> decide +kernel
  have ready : ¬ etcQuotes.suspends 11 := by
    simp [ExtendedClose.QuoteEvidence.suspends, ExtendedClose.QuoteEvidence.localBlocks,
      ExtendedClose.QuoteEvidence.awayBlocks, etcQuotes]
  exact ⟨⟨active, ready, rfl⟩, trivial, rfl, by decide, by decide, by decide,
    by change 500 ≤ 500; decide, trivial⟩

end MarketMath.Examples.MinimumQuantity
