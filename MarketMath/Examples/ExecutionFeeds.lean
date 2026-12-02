import MarketMath.Examples.VolatilityFeed
import MarketMath.Markets.US.Nasdaq.Equity4.ExecutionObservations

namespace MarketMath.Examples.ExecutionFeeds

open Wire US.MarketData Nasdaq.Equity4

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def be (width value : Nat) : Bytes :=
  (List.range width).map fun index => UInt8.ofNat (value / (256 ^ (width - index - 1)))

private def advertised (tag : Char) : Bytes := [ascii tag] ++ be 2 7 ++ be 2 0 ++ be 6 39500000000000

private def directory : Bytes :=
  advertised 'R' ++ text "XYZ     QN" ++ be 4 100 ++ text "NC  PNN2N" ++ be 4 0 ++ text "N"

private def restingAddition : Bytes :=
  advertised 'F' ++ be 8 801 ++ text "S" ++ be 4 75 ++ text "XYZ     " ++ be 4 103500 ++ text "MPID"

private def pricedFill : Bytes :=
  advertised 'C' ++ be 8 801 ++ be 4 40 ++ be 8 126 ++ text "N" ++ be 4 100000

private def replacement : Bytes :=
  advertised 'U' ++ be 8 801 ++ be 8 802 ++ be 4 31 ++ be 4 110000

private def displayCapture : ReceivedSlice :=
  VolatilityFeed.capture [directory, restingAddition, pricedFill, advertised 'B' ++ be 8 126, replacement]

private def replayedDisplay : Option ITCH.DisplayReplay := do
  let messages ← displayCapture.typed ITCH.decodeOrderMessage
  ITCH.replayDisplay .empty messages

private structure VisibleFillCheck where
  reference : Nat
  beforeShares : Nat
  remainingShares : Nat
  price : Rat
  printable : Bool
  deriving DecidableEq

private structure ReplacementCheck where
  remainingShares : Nat
  price : Rat
  symbol : Bytes
  attribution : Option Bytes
  deriving DecidableEq

theorem replacement_keeps_identity_after_nonprintable_execution_and_break :
    (replayedDisplay.map fun visible =>
      let replacement := visible.finalBook.liveAt 802
      let notices := visible.notices.filterMap fun item =>
        match item.value.notice with
        | .displayed fill => some (VisibleFillCheck.mk fill.reference fill.priorDisplayed fill.remainingDisplayed
            fill.executionPrice fill.printable)
        | _ => none
      (visible.finalBook.sharesAt 801,
        replacement.map (fun order => ReplacementCheck.mk order.shares order.price
          order.identity.symbol order.identity.attribution),
        notices)) =
      some (0, some ⟨31, 11, text "XYZ", some (text "MPID")⟩, [⟨801, 75, 35, 10, false⟩]) := by
  decide +kernel

private def realDirectory : Bytes := [0x52, 0x1c, 0x95, 0x00, 0x00, 0x0a, 0x19, 0x7a, 0xa4, 0x7e, 0x8d, 0x4e, 0x42,
   0x49, 0x53, 0x20, 0x20, 0x20, 0x20, 0x51, 0x4e, 0x00, 0x00, 0x00, 0x64, 0x4e,
   0x4f, 0x5a, 0x20, 0x50, 0x4e, 0x4e, 0x32, 0x4e, 0x00, 0x00, 0x00, 0x00, 0x4e]
private def realAdd : Bytes := [0x41, 0x1c, 0x95, 0x00, 0x00, 0x0d, 0x18, 0xdb, 0x86, 0x62, 0x71, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x71, 0xff, 0x53, 0x00, 0x00, 0x06, 0x77, 0x4e, 0x42,
   0x49, 0x53, 0x20, 0x20, 0x20, 0x20, 0x00, 0x0e, 0xa6, 0x00]
private def realExecution : Bytes := [0x45, 0x1c, 0x95, 0x00, 0x02, 0x0d, 0x18, 0xdd, 0x89, 0x95, 0xf2, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x71, 0xff, 0x00, 0x00, 0x00, 0x64, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x5e, 0x5f]

/-- File record ordinals from the bounded public TotalView-ITCH sample.
The three records are an order-local subsequence of the BinaryFile. -/
private def historicalReplay : Option ITCH.DisplayReplay := do
  let located ← [(8779, realDirectory), (311374, realAdd), (311609, realExecution)].mapM
    (fun (ordinal, bytes) =>
      match ITCH.decodeOrderMessage bytes with
      | .parsed message => some (Located.mk ordinal message)
      | _ => none)
  ITCH.replayDisplay .empty located

private structure HistoricalCheck where
  ordinal : Nat
  matchNumber : Nat
  priorDisplayed : Nat
  executedShares : Nat
  price : Rat
  deriving DecidableEq

theorem public_nasdaq_sample_consumes_one_hundred_of_1655_displayed_shares :
    (historicalReplay.map fun result =>
      (result.finalBook.sharesAt 29183,
        result.notices.filterMap fun observed =>
          match observed.value.notice with
          | .displayed fill =>
              some (HistoricalCheck.mk observed.sequence fill.matchNumber fill.priorDisplayed fill.amount
                fill.executionPrice)
          | _ => none)) =
      some (1555, [⟨311609, 24159, 1655, 100, 96⟩]) := by
  decide +kernel

private def ouchFill : OUCH.Execution := ⟨40, 10, ascii 'A', 126⟩

private def tagChannel (channel : Nat) : Bytes := [2, 28, UInt8.ofNat channel]

private def ouchExecution (channel : Nat) : Bytes :=
  text "E" ++ be 8 39500000000000 ++ be 4 7 ++ be 4 40 ++ be 8 100000 ++ text "A" ++ be 8 126 ++
    be 2 3 ++ tagChannel channel

private def privateCapture (channel : Nat) : OUCH.AccountCapture Nat Nat :=
  ⟨5, 9, 301, [ouchExecution channel], True⟩

private def privateFill (channel : Nat) : OUCH.ObservedExecution :=
  ⟨301, ⟨channel, 7⟩, 39500000000000, ouchFill⟩

private def documentedPair : PrivateExecutionPair Nat Nat :=
  ⟨privateCapture 2, privateCapture 3, privateFill 2, privateFill 3, True, True⟩

private def privateId (_ : Unit) (_ : Unit) (resting : Bool) : Nat × OUCH.RequestKey :=
  (9, ⟨if resting then 3 else 2, 7⟩)

theorem same_numeric_user_reference_on_two_channels_confirms_both_book_legs :
    (withPairedExecutionObservations submittedExample (fun _ _ => documentedPair)
      (fun _ => 5) (fun _ _ => True) privateId).step beforeExample () exampleExecution afterExample := by
  have base : (withEquity4BookRules submittedExample).step beforeExample () exampleExecution afterExample := by
    refine ⟨rfl, ?_⟩
    refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, trivial, ?_⟩
    intro security order unaffected
    cases security
    cases order with
    | false => exact (unaffected (Or.inl rfl)).elim
    | true => exact (unaffected (Or.inr rfl)).elim
  refine ⟨base, fun _ => ?_⟩
  refine ⟨trivial, trivial, rfl, rfl, rfl, rfl, by decide, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨trivial, [⟨301, ⟨39500000000000, ⟨2, 7⟩, .executed ouchFill, [⟨28, [2]⟩]⟩⟩],
      by decide +kernel, ?_⟩
    exact List.mem_singleton_self _
  · refine ⟨trivial, [⟨301, ⟨39500000000000, ⟨3, 7⟩, .executed ouchFill, [⟨28, [3]⟩]⟩⟩],
      by decide +kernel, ?_⟩
    exact List.mem_singleton_self _

theorem incorrect_ouch_appendage_length_fails_before_a_fill_is_observed :
    (match OUCH.decodeExecutionMessage ((ouchExecution 2).set 35 4) with
     | .malformed => true
     | _ => false) = true := by
  decide +kernel

private def rawAcknowledgement : Bytes :=
  text "A" ++ be 8 39499999000000 ++ be 4 7 ++ text "S" ++ be 4 125 ++ text "XYZ     " ++ be 8 103500 ++
    text "0A" ++ be 8 800 ++ text "ANNL" ++ text "CASE0000000001" ++ be 2 3 ++ tagChannel 3

private def rawPriority : Bytes :=
  text "T" ++ be 8 39499999900000 ++ be 4 7 ++ be 8 103500 ++ text "Y" ++ be 8 803 ++ be 2 3 ++ tagChannel 3

private def rawRestatement (reference timestamp : Nat) : Bytes :=
  let options := [9, 1] ++ be 8 reference ++ [5, 22] ++ be 4 75 ++ [9, 23] ++ be 8 103500 ++ tagChannel 3
  text "R" ++ be 8 timestamp ++ be 4 7 ++ text "R" ++ be 2 options.length ++ options

private def accountHistory : OUCH.AccountCapture Nat Nat :=
  ⟨5, 9, 300, [rawAcknowledgement, rawRestatement 899 39499999800000, rawPriority,
    rawRestatement 801 39499999980000, ouchExecution 3], True⟩

private def currentRestingFill : OUCH.ObservedExecution := { privateFill 3 with sequence := 304 }

private def publicRestingFill : ITCH.DisplayedFill :=
  ⟨801, ⟨7, text "XYZ", .sell, some (text "MPID")⟩, 126, 75, 40, 35, 10, false⟩

theorem current_ouch_reserve_reference_binds_itch_execution_without_using_stale_alias :
    (∃ result, ITCH.ReceivedDisplay .empty displayCapture result ∧
      ⟨103, ⟨ITCH.header pricedFill, .displayed publicRestingFill⟩⟩ ∈ result.notices) ∧
    accountHistory.bindsDisplayedExecution currentRestingFill publicRestingFill True := by
  constructor
  · refine ⟨replayedDisplay.getD ⟨.empty, []⟩,
      ⟨trivial, (displayCapture.typed ITCH.decodeOrderMessage).getD [], by decide +kernel, ?_⟩,
      by decide +kernel⟩
    rfl
  · let messages := (decodePrefix OUCH.decodeExecutionMessage accountHistory.firstSequence accountHistory.frames).getD []
    refine ⟨trivial, trivial, messages, by decide +kernel, by decide +kernel, ⟨text "XYZ", 803, some 801⟩,
      by decide +kernel, Or.inr rfl, rfl, rfl, rfl, rfl⟩

end MarketMath.Examples.ExecutionFeeds
