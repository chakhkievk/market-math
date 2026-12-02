import MarketMath.Examples.CircuitBreakerBook

namespace MarketMath.Examples.VolatilityFeed

open Wire US.MarketData
open Nasdaq.Equity4.Rule4121
open Examples.CircuitBreakerBook

private def be (width value : Nat) : Bytes :=
  (List.range width).map fun index => UInt8.ofNat (value / (256 ^ (width - index - 1)))

def feedSession : Bytes := text "20261202A "

def packet (first : Nat) (payload : List Bytes) : Bytes :=
  feedSession ++ be 8 first ++ be 2 payload.length ++
    payload.flatMap (fun item => be 2 item.length ++ item)

def sampleReceiver : MoldUDP64.Receiver := .empty feedSession

def capture (messages : List Bytes) : ReceivedSlice :=
  let ingress := MoldUDP64.decode (packet 101 messages) >>= sampleReceiver.accept
  ⟨ingress.getD sampleReceiver, 101, 101 + messages.length, True⟩

def thresholdTime : Nat := 1796216400000000000
def breachTime : Nat := 1796243100000000000

def utpHeader (tag origin : Char) (disseminated : Nat) : Bytes :=
  [ascii '1', ascii 'A', ascii tag, ascii origin, ascii ' '] ++ be 8 disseminated ++ be 8 0 ++ be 8 0

def ac (disseminated levelOne : Nat) : Bytes :=
  utpHeader 'C' 'E' disseminated ++ be 8 levelOne ++ be 8 87000000 ++ be 8 80000000

def ad (disseminated : Nat) (level : Char) : Bytes :=
  utpHeader 'D' 'E' disseminated ++ [ascii level]

def sampleCapture : ReceivedSlice :=
  capture [ac (thresholdTime - 1000000000) 94000000, ac thresholdTime 93000000,
    ad breachTime '1', ac (breachTime + 1) 92000000]

def breachAtCorrectedThreshold : UTP.BreachReport :=
  ⟨103, breachTime, .one, some ⟨102, thresholdTime, ⟨93, 87, 80⟩⟩⟩

theorem preceding_ac_revision_controls_ad_and_later_update_leaves_it_alone :
    (sampleCapture.typed UTP.decode).map (UTP.marketBreaches none) = some [breachAtCorrectedThreshold] := by
  decide +kernel

def processor : ProcessorWitness Nat Unit where
  capture := sampleCapture
  utcToVenue utc :=
    if utc = thresholdTime then some ⟨5, 28800⟩
    else if utc = breachTime then some regularLevelOne.atTime
    else none
  frameAvailableForDeclaration _ _ := True
  symbolOf _ := text "XYZ"
  needsLevelThreeCarryover _ := True

theorem raw_sip_capture_supports_verified_nasdaq_halt_transition :
    (withEitherSIPVolatilityEvidence market (fun _ _ => processor) (fun _ _ => ⟨[], False, fun _ => False⟩) id).step
      beforeHalt regularLevelOne.atTime (.declare regularLevelOne) marketHalted := by
  refine ⟨clocked_market_halts_then_reopens_on_same_five_share_allocation.1, Or.inl ⟨trivial, ?_⟩⟩
  have decoded := preceding_ac_revision_controls_ad_and_later_update_leaves_it_alone
  cases read : sampleCapture.typed UTP.decode with
  | none =>
      rw [read] at decoded
      cases decoded
  | some messages =>
      rw [read] at decoded
      have reports := Option.some.inj decoded
      refine ⟨messages, read, breachAtCorrectedThreshold, ?_, rfl, ⟨102, thresholdTime, ⟨93, 87, 80⟩⟩, rfl,
        by decide, le_rfl, ⟨5, 28800⟩, regularLevelOne.atTime, ?_, ?_, rfl, rfl,
        Or.inr ⟨rfl, by decide +kernel⟩, Or.inr ⟨rfl, le_rfl⟩, trivial, trivial⟩
      · rw [reports]
        exact List.mem_singleton_self _
      · simp [processor]
      · simp [processor, breachAtCorrectedThreshold, breachTime, thresholdTime]

def sampleAH (symbol : Bytes) (action : Char) (reason : Bytes) : Bytes :=
  utpHeader 'H' 'Q' breachTime ++ symbol ++ [ascii action] ++ be 4 9 ++ be 8 breachTime ++ reason

theorem transport_order_recovers_carryover_even_with_repeated_internal_sequence :
    ((capture [
        sampleAH (text "XYZ        ") 'H' (text "MWC0  "),
        sampleAH (text "XYZ        ") 'Q' (text "      "),
        ad breachTime '3',
        sampleAH (text "XYZ        ") 'T' (text "      ")]).typed UTP.decode >>=
      (fun messages => (UTP.carryoverThreeActions messages (text "XYZ")).map
        (fun actions => (actions.1.sequence, actions.2.1.sequence, actions.2.2.sequence)))) =
        some (101, 102, 104) := by
  decide +kernel

def cqsCurrent : Bytes :=
  be 2 51 ++ text "MKS" ++ List.replicate 21 0 ++ be 8 93500001 ++ be 8 87000000 ++ be 8 80000000 ++ [0]

def itchCurrent : Bytes :=
  text "V" ++ List.replicate 10 0 ++ be 8 9350000100 ++ be 8 8700000000 ++ be 8 8000000000

def cqsBreach : Bytes :=
  be 2 28 ++ text "MLS" ++ List.replicate 21 0 ++ [ascii '1', 0]

private def cqsBlock (first utc : Nat) (origin : Char) (messages : List Bytes) : Bytes :=
  let content := messages.flatten
  let body := if content.length % 2 = 1 then content ++ [0] else content
  let header := [2] ++ be 2 (20 + body.length) ++ [ascii 'Q', ascii origin] ++
    be 4 first ++ be 1 messages.length ++ be 4 (utc / 1000000000) ++ be 4 (utc % 1000000000)
  let checksum := CQS.blockChecksum (header ++ [0, 0] ++ body)
  header ++ be 2 checksum ++ body

def cqsBreachReceipt : CQS.BlockReceipt Nat :=
  ⟨cqsBlock 102 (breachTime - 1000000000) 'O' [cqsBreach], ⟨5, 55499⟩, fun _ => false⟩

def cqsThresholdReceipt : CQS.BlockReceipt Nat :=
  ⟨cqsBlock 101 thresholdTime 'V' [cqsCurrent], regularLevelOne.atTime, (· == 101)⟩

def cqsCapture : CQS.Capture Nat :=
  CQS.captureFromBlocks 101 103 [cqsBreachReceipt, cqsThresholdReceipt] True (fun _ => True)

theorem requested_cqs_retransmit_restores_send_order_with_original_receive_clocks :
    (CQS.blockPrefix 101 103 [cqsBreachReceipt, cqsThresholdReceipt]).map
      (List.map fun received => (received.time, received.bytes)) =
      some [(regularLevelOne.atTime, cqsCurrent), (⟨5, 55499⟩, cqsBreach)] := by
  decide +kernel

theorem cqs_line_integrity_and_unsolicited_retransmit_do_not_fill_gap :
    CQS.blockPrefix 101 103 [cqsBreachReceipt,
      ⟨cqsBlock 101 breachTime 'O' [be 2 26 ++ text "CTS" ++ List.replicate 21 0],
        regularLevelOne.atTime, fun _ => true⟩,
      {cqsThresholdReceipt with requested := fun _ => false}] = none := by
  decide +kernel

theorem cqs_checksum_rejects_modified_datagram :
    CQS.decodeBlock (cqsThresholdReceipt.bytes.set 20 1) = none := by
  decide +kernel

theorem cqs_sip_can_supply_declaration_when_utp_capture_is_unavailable :
    (withEitherSIPVolatilityEvidence market (fun _ _ => { processor with capture := capture [ad breachTime '2'] })
      (fun _ _ => cqsCapture) id).step
      beforeHalt regularLevelOne.atTime (.declare regularLevelOne) marketHalted := by
  refine ⟨clocked_market_halts_then_reopens_on_same_five_share_allocation.1, Or.inr ⟨trivial, trivial, ?_⟩⟩
  refine ⟨[(regularLevelOne.atTime, .thresholds ⟨93500001 / 1000000, 87, 80⟩)], [],
    ⟨5, 55499⟩, regularLevelOne.atTime, ⟨93500001 / 1000000, 87, 80⟩, ?_, by simp, rfl, rfl, rfl,
    Or.inr ⟨rfl, le_rfl⟩, Or.inr ⟨rfl, by decide +kernel⟩, by decide +kernel⟩
  have known : CQS.marketReports cqsCapture.receivedInFeedOrder =
      some [(regularLevelOne.atTime, .thresholds ⟨93500001 / 1000000, 87, 80⟩),
        (⟨5, 55499⟩, .breached .one)] := by
    decide +kernel
  exact known

theorem cqs_and_itch_decode_same_index_threshold_at_distinct_precisions :
    (match CQS.decode cqsCurrent with
     | .parsed ⟨_, _, .thresholds values⟩ => some values.levelOne
     | _ => none) = some (93500001 / 1000000) ∧
    (match ITCH.decode itchCurrent with
     | .parsed ⟨_, .market (.thresholds values)⟩ => some values.levelOne
     | _ => none) = some (93500001 / 1000000) := by
  decide +kernel

/-- One stock-trading frame from the bounded prefix of Nasdaq's
public TotalView file S112825-v50.txt.gz. -/
private def publicItchH : Bytes :=
  [0x48, 0x00, 0x01, 0x00, 0x00, 0x0a, 0x19, 0x75, 0x18, 0x17, 0xc9,
   0x41, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x54, 0x20, 0x20, 0x20, 0x20, 0x20]

theorem nasdaq_public_itch_frame_decodes_stock_locate_and_trade_state :
    ITCH.decode publicItchH = .parsed ⟨⟨1, 0, 0x0a19751817c9⟩, .security (text "A") .tradingOnNasdaq []⟩ := by
  decide +kernel

def heartbeatAfterGap : Bytes := feedSession ++ be 8 102 ++ [0, 0]

theorem heartbeat_cannot_turn_gap_into_receiver_evidence :
    ((MoldUDP64.decode heartbeatAfterGap >>= sampleReceiver.accept).map
      (fun receiver => (receiver.advertisedNext, receiver.prefix 101 102))) = some (102, none) := by
  decide +kernel

theorem late_retransmission_recovers_original_feed_order :
    ((do
        let later ← MoldUDP64.decode (packet 102 [ad breachTime '2'])
        let buffered ← sampleReceiver.accept later
        let earlier ← MoldUDP64.decode (packet 101 [ad thresholdTime '1'])
        buffered.accept earlier).bind (fun receiver => receiver.prefix 101 103)) =
      some [ad thresholdTime '1', ad breachTime '2'] := by
  decide +kernel

def ap (disseminated effective : Nat) (cause : Char) (lower upper : Nat) : Bytes :=
  utpHeader 'P' 'E' disseminated ++ text "XYZ        " ++ [ascii cause] ++ be 8 effective ++
    be 8 lower ++ be 8 upper

def bandCapture : ReceivedSlice :=
  capture [ap thresholdTime thresholdTime 'B' 9000000 11000000,
    ap breachTime breachTime 'D' 0 0]

theorem recovered_ap_band_is_available_before_suspension :
    UTP.regularBands bandCapture (text "XYZ") thresholdTime =
      .effective ⟨9, 11⟩ := by
  have seen : (bandCapture.typed UTP.decode >>= fun values =>
      UTP.latestBandAt values (text "XYZ") thresholdTime) =
        some ⟨text "XYZ", .intraday, thresholdTime, 9, 11⟩ := by decide +kernel
  rw [UTP.regularBands, seen]
  have ordered : (0 : Rat) < 9 ∧ (9 : Rat) ≤ 11 := by decide +kernel
  simp [UTP.PriceBand.regularTwoSidedReading, ordered]

theorem recovered_ap_suspension_blocks_the_stale_band :
    UTP.regularBands bandCapture (text "XYZ") breachTime = .missingApplicableBands := by
  have seen : (bandCapture.typed UTP.decode >>= fun values =>
      UTP.latestBandAt values (text "XYZ") breachTime) =
        some ⟨text "XYZ", .suspended, breachTime, 0, 0⟩ := by decide +kernel
  rw [UTP.regularBands, seen]
  rfl

end MarketMath.Examples.VolatilityFeed
