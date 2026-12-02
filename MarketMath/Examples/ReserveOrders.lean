import MarketMath.Examples.ExecutionFeeds
import MarketMath.Markets.US.Nasdaq.Equity4.ReserveBook

namespace MarketMath.Examples.ReserveOrders

open Nasdaq.Equity4 Nasdaq.Equity4.Reserve US.RegNMS US.MarketData

private def request : EntryRequest := ⟨.shares100, .ouch, true, 3200, 200, .fixed⟩

theorem reserve_entry_presents_all_shares_and_posts_small_residual_in_full :
    request.posts 3200 3050 0 150 200 ⟨150, 0⟩ := by
  refine ⟨by decide, rfl, rfl, ?_, rfl⟩
  intro _
  exact ⟨by decide, rfl⟩

theorem operative_lot_changes_odd_lot_protocol_handling_and_rounding :
    entryTreatment .shares40 .ouch true 39 = .reject ∧
      entryTreatment .shares40 .rash true 39 = .displayEntire ∧
      entryTreatment .shares40 .fix true 39 = .displayEntire ∧
      entryTreatment .shares40 .ouch false 39 = .hideEntire ∧
      DisplayInstruction.fixed.permits .shares40 99 80 := by
  unfold DisplayInstruction.permits
  decide +kernel

theorem random_reserve_uses_the_rule_endpoints_and_lot_grid :
    (DisplayInstruction.random 500).permits .shares100 600 100 ∧
      (DisplayInstruction.random 500).permits .shares100 600 1000 ∧
      ¬ (DisplayInstruction.random 500).permits .shares100 600 1100 ∧
      ¬ (DisplayInstruction.random 500).permits .shares100 600 150 := by
  unfold DisplayInstruction.permits
  decide +kernel

private def terms : Terms := ⟨.shares100, .buy, 200, .fixed⟩
private def original : DisplayedPortion := ⟨801, 200, 10, 10, 21⟩
private def hidden : HiddenPortion := ⟨3000, 10, 23⟩
private def firstPieces : Pieces := ⟨hidden, [original]⟩
private def afterEntry : State := .opened firstPieces

private def fillEvent : Nat := 101
private def afterFill : State :=
  ⟨⟨hidden, [{original with shares := 50}]⟩, insert fillEvent ∅, insert fillEvent ∅⟩

private def reentry : PostingContext := .racedWithDisplay 10 (1 / 100)
private def refresh : Refresh :=
  ⟨fillEvent, 200, ⟨200, 999 / 100, 999 / 100, false, false⟩, 802, 30⟩

private def afterRefresh : State :=
  ⟨⟨{hidden with shares := 2800}, afterFill.pieces.displayed ++ [refresh.portion]⟩,
    afterFill.pendingRefresh \ {fillEvent}, afterFill.observedExecutions⟩

theorem reserve_example_execution_leaves_fifty_shares_and_registers_refresh :
    afterEntry.executes afterFill terms.lot fillEvent 150 (.displayed 801) := by
  refine ⟨?_, by decide, [], original, [], rfl, rfl, by decide, rfl, rfl, fun _ => rfl, ?_⟩
  · intro impossible
    exact impossible
  · intro misses
    exact (misses ⟨by decide, by decide⟩).elim

theorem reserve_example_refresh_keeps_old_display_and_adds_new_child :
    afterFill.refreshes afterRefresh terms reentry refresh := by
  refine ⟨Or.inl rfl, Or.inl rfl, ⟨by decide, rfl⟩, by decide, by decide, rfl,
    ⟨rfl, rfl, by decide +kernel, by decide +kernel, rfl⟩, ?_, by decide, rfl⟩
  intro old found
  have same : old = {original with shares := 50} := List.mem_singleton.mp found
  subst old
  exact ⟨by decide, by decide⟩

theorem reserve_example_better_priced_hidden_still_precedes_new_visible :
    Rule4757.ordinaryPrecedes .buy afterRefresh.pieces.hidden.key refresh.portion.key :=
  hidden_portion_outprices_reentered_display .buy _ _ (by change (999 / 100 : Rat) < 10; decide +kernel)

private def afterHiddenExecution : State :=
  ⟨{ afterRefresh.pieces with hidden := {afterRefresh.pieces.hidden with shares := 99} },
    afterRefresh.pendingRefresh, insert 103 afterRefresh.observedExecutions⟩

theorem small_hidden_remainder_after_hidden_execution_stays_unpublished :
    afterRefresh.executes afterHiddenExecution terms.lot 103 2701 .hidden ∧
      afterHiddenExecution.pieces.hidden.shares = 99 ∧
      afterHiddenExecution.pieces.displayed = afterRefresh.pieces.displayed := by
  refine ⟨⟨?_, by decide, by decide, rfl⟩, rfl, rfl⟩
  rintro (eq | absent)
  · exact (by decide : (103 : Nat) ≠ 101) eq
  · exact absent

private abbrev OrderId (_ : Unit) := Bool
private abbrev Quantities := QuantityBook OrderId (fun _ => Nat)

private def start : Book OrderId := ⟨fun _ resting => if resting then 0 else 150, fun _ _ => none⟩

private def withResting (incoming : Nat) (state : State) : Book OrderId :=
  ⟨fun _ resting => if resting then state.pieces.total else incoming,
    fun _ resting => if resting then some state else none⟩

private theorem consistentResting (incoming : Nat) (state : State) : (withResting incoming state).consistent := by
  intro _ resting observed found
  cases resting with
  | false => cases found
  | true => cases found; rfl

private def securityUnits : SecurityUnits :=
  ⟨some .shares100, .beforeAmendment, True, fun _ => False, fun _ => True⟩

private def evidence : ExecutionEvidence OrderId where
  units _ := securityUnits
  tickBasisForLock _ lockingPrice := some lockingPrice
  termsAt _ order := if order then some terms else none
  selectedPortion _ order := if order then some (.displayed 801) else none
  executionEvent := fillEvent

private def initial : InitialPosting :=
  ⟨request, .buy, 3200, 0, 0, 3200, 200, ⟨200, 3000⟩, .ordinary (fun shown ranked => shown = 10 ∧ ranked = 10)⟩

private def base : OpenSystem Quantities Unit (BookAction OrderId (fun _ => Nat)) :=
  ⟨fun _ _ _ _ => True⟩

private def reserveBook : OpenSystem (Book OrderId) Unit (Action OrderId) :=
  withReserveRules ⟨fun _ _ _ _ => True⟩ base (fun _ _ => evidence)

theorem reserve_order_posts_executes_and_refreshes_in_shared_quantity_book :
    reserveBook.Executes start [
      ((), .initialPosting (security := ()) true initial),
      ((), .core (.execute (security := ()) false true 150 10 none)),
      ((), .refresh (security := ()) true reentry refresh)] (withResting 0 afterRefresh) := by
  refine .cons (next := withResting 150 afterEntry) ?_ (.cons (next := withResting 0 afterFill) ?_ (.cons ?_ (.nil _)))
  · refine ⟨trivial, ?_, consistentResting 150 afterEntry, rfl, rfl, rfl, rfl, rfl, ?_, trivial, by decide, firstPieces, ?_,
      ?_, rfl, ?_, ?_⟩
    · intro _ _ _ impossible
      cases impossible
    · exact ⟨by decide, rfl, rfl, fun _ => ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨rfl, original, rfl, rfl⟩
    · intro shown found
      have same : shown = original := List.mem_singleton.mp found
      subst shown
      exact ⟨rfl, rfl⟩
    · intro security order unaffected
      cases security
      cases order with
      | false => rfl
      | true => exact (unaffected rfl).elim
    · intro security order unaffected
      cases security
      cases order with
      | false => rfl
      | true => exact (unaffected rfl).elim
  · refine ⟨trivial, consistentResting 150 afterEntry, consistentResting 0 afterFill, ⟨trivial, ?_⟩, ⟨rfl, rfl⟩,
      ⟨rfl, afterEntry, afterFill, .displayed 801, rfl, rfl, rfl,
        reserve_example_execution_leaves_fifty_shares_and_registers_refresh⟩, ?_⟩
    · refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, trivial, ?_⟩
      intro security order unaffected
      cases security
      cases order with
      | false => exact (unaffected (Or.inl rfl)).elim
      | true => exact (unaffected (Or.inr rfl)).elim
    · intro security order unaffected
      cases security
      cases order with
      | false => exact (unaffected (Or.inl rfl)).elim
      | true => exact (unaffected (Or.inr rfl)).elim
  · refine ⟨trivial, consistentResting 0 afterFill, consistentResting 0 afterRefresh, ?_, ?_, ?_,
      terms, afterFill, afterRefresh, rfl, rfl, rfl, rfl, reserve_example_refresh_keeps_old_display_and_adds_new_child⟩
    · funext security order
      cases security
      cases order <;> rfl
    · intro security order unaffected
      cases security
      cases order with
      | false => rfl
      | true => exact (unaffected rfl).elim
    · refine ⟨10, rfl, ?_⟩
      change (1 / 100 : Rat) = TickSchedule.beforeAmendment.increment 10
      exact (penny_schedule_at_or_above_dollar (by decide +kernel)).symm

private def be (width value : Nat) : Wire.Bytes :=
  (List.range width).map fun index => UInt8.ofNat (value / (256 ^ (width - index - 1)))

private def eventNanos : Nat := 39600000000000

private def itchEnvelope (tag : Char) (timestamp : Nat) : Wire.Bytes :=
  [Wire.ascii tag] ++ be 2 7 ++ be 2 0 ++ be 6 timestamp

private def executionRecord : Wire.Bytes :=
  itchEnvelope 'E' eventNanos ++ be 8 801 ++ be 4 150 ++ be 8 126

private def additionRecord : Wire.Bytes :=
  itchEnvelope 'A' (eventNanos + 1) ++ be 8 802 ++ Wire.text "B" ++ be 4 200 ++
    Wire.text "XYZ     " ++ be 4 99900

private def restatementOptions : Wire.Bytes :=
  [9, 1] ++ be 8 802 ++ [5, 22] ++ be 4 200 ++ [9, 23] ++ be 8 99900

private def restatementRecord : Wire.Bytes :=
  Wire.text "R" ++ be 8 (eventNanos + 1) ++ be 4 55 ++ Wire.text "R" ++ be 2 restatementOptions.length ++
    restatementOptions

private def publicExecution : ITCH.OrderMessage := ⟨⟨7, 0, eventNanos⟩, .execute ⟨801, 150, 126, none⟩⟩
private def publicAddition : ITCH.OrderMessage :=
  ⟨⟨7, 0, eventNanos + 1⟩, .add ⟨802, .buy, 200, Wire.text "XYZ", 999 / 100, none⟩⟩

private def privateRestatement : OUCH.Message :=
  ⟨eventNanos + 1, ⟨0, 55⟩, .restated (Wire.ascii 'R') (some 802) (some 200) (some (999 / 100)),
    [⟨1, be 8 802⟩, ⟨22, be 4 200⟩, ⟨23, be 8 99900⟩]⟩

theorem itch_debit_precedes_new_display_and_matches_ouch_restatement :
    ITCH.decodeOrderMessage executionRecord = .parsed publicExecution ∧
      ITCH.decodeOrderMessage additionRecord = .parsed publicAddition ∧
      OUCH.decodeExecutionMessage restatementRecord = .parsed privateRestatement ∧
      refresh.agreesWithPublication 801 (Wire.text "XYZ") (fun sequence venue => sequence = 610 ∧ venue = fillEvent)
        ⟨610, publicExecution⟩ ⟨611, publicAddition⟩ privateRestatement := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by exact ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end MarketMath.Examples.ReserveOrders
