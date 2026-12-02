import MarketMath.Information.MoldUDP64
import MarketMath.Markets.US.MarketData.VolatilityMessages
import MarketMath.Markets.US.Nasdaq.Equity4.CircuitBreakerBook

/-! Observations ordered by their one-feed transport sequence. A declaration
uses processor evidence before the venue transition; a public resumption
observation is checked retrospectively as an output of a transition. -/

namespace MarketMath.US.MarketData

open Wire
open Nasdaq.Equity4.Rule4121

structure Located (Message : Type*) where
  sequence : Nat
  value : Message
  deriving DecidableEq

def decodePrefix {Message : Type*} (decode : Bytes → Decode Message) :
    Nat → List Bytes → Option (List (Located Message))
  | _, [] => some []
  | sequence, data :: rest => do
      match decode data with
      | .malformed => none
      | .unrelated => decodePrefix decode (sequence + 1) rest
      | .parsed value =>
          let processed ← decodePrefix decode (sequence + 1) rest
          pure (⟨sequence, value⟩ :: processed)

theorem malformed_frame_blocks_decoded_prefix {Message : Type*} {decode : Bytes → Decode Message}
    {data : Bytes} {sequence : Nat} {rest : List Bytes}
    (invalid : decode data = .malformed) : decodePrefix decode sequence (data :: rest) = none := by
  simp [decodePrefix, invalid]

structure ReceivedSlice where
  received : MoldUDP64.Receiver
  firstSequence : Nat
  stopBeforeSequence : Nat
  /-- The subscriber and session-day boundary must be established by the
  capture adapter. A numeric sequence alone cannot establish that boundary. -/
  sessionAndCoverageCertified : Prop

def ReceivedSlice.typed {Message : Type*} (capture : ReceivedSlice) (decode : Bytes → Decode Message) :
    Option (List (Located Message)) :=
  match capture.received.prefix capture.firstSequence capture.stopBeforeSequence with
  | none => none
  | some bytes => decodePrefix decode capture.firstSequence bytes

theorem receiver_gap_denies_typed_observation {Message : Type*} {capture : ReceivedSlice}
    {decode : Bytes → Decode Message}
    (noPrefix : capture.received.prefix capture.firstSequence capture.stopBeforeSequence = none) :
    capture.typed decode = none := by
  simp [ReceivedSlice.typed, noPrefix]

namespace UTP

def isProcessor (message : Message) : Bool := message.header.origin == ascii 'E'
def isNasdaq (message : Message) : Bool := message.header.origin == ascii 'Q'

structure ThresholdReport where
  sequence : Nat
  utcNanos : Nat
  values : Thresholds
  deriving DecidableEq

structure BreachReport where
  sequence : Nat
  utcNanos : Nat
  level : Level
  thresholdsAtBreach : Option ThresholdReport
  deriving DecidableEq

/-- Every status is paired only with the most recent preceding AC in this
certified session prefix. Later corrections cannot change earlier receipts. -/
def marketBreaches : Option ThresholdReport → List (Located Message) → List BreachReport
  | _, [] => []
  | latest, located :: rest =>
      let message := located.value
      if isProcessor message then
        match message.event with
        | .market (.thresholds prices) =>
            marketBreaches (some ⟨located.sequence, message.header.sipUTCNanos, prices⟩) rest
        | .market (.breached level) =>
            ⟨located.sequence, message.header.sipUTCNanos, level, latest⟩ :: marketBreaches latest rest
        | _ => marketBreaches latest rest
      else marketBreaches latest rest

def securityActions (messages : List (Located Message)) (symbol : Bytes) :
    List (Located SecurityAction) :=
  messages.filterMap fun located =>
    match located.value.event with
    | .security action =>
        if isNasdaq located.value && action.symbol == symbol then some ⟨located.sequence, action⟩ else none
    | _ => none

theorem global_report_cannot_mutate_security_action {loc : Located Message}
    {status : MarketStatus} (market : loc.value.event = .market status)
    (rest : List (Located Message)) (symbol : Bytes) :
    securityActions (loc :: rest) symbol = securityActions rest symbol := by
  simp [securityActions, market]

def centerActions (messages : List (Located Message)) (symbol : Bytes) (center : UInt8) :
    List (Located CenterAction) :=
  messages.filterMap fun located =>
    match located.value.event with
    | .center action =>
        if action.symbol == symbol && action.center == center then some ⟨located.sequence, action⟩ else none
    | _ => none

def confirmsTrading (messages : List (Located Message)) (symbol : Bytes) (center : UInt8) : Prop :=
  (∃ crossSRO, (securityActions messages symbol).getLast? = some crossSRO ∧
    crossSRO.value.action = .tradeResumed) ∧
  (∀ localAction, (centerActions messages symbol center).getLast? = some localAction →
    localAction.value.action = .tradeResumed)

theorem quotation_only_does_not_confirm_trading {messages : List (Located Message)}
    {symbol : Bytes} {center : UInt8} {change : Located SecurityAction}
    (lastAction : (securityActions messages symbol).getLast? = some change)
    (quoteOnly : change.value.action = .quoteOnly) : ¬ confirmsTrading messages symbol center := by
  rintro ⟨⟨claimed, last, trades⟩, _⟩
  have same := Option.some.inj (last.symm.trans lastAction)
  subst claimed
  rw [quoteOnly] at trades
  cases trades

def latestBandAt (messages : List (Located Message)) (symbol : Bytes) (atUTCNanos : Nat) :
    Option PriceBand :=
  (messages.filterMap fun located =>
    match located.value.event with
    | .bands band =>
        if isProcessor located.value && band.symbol == symbol &&
          decide (band.effectiveUTCNanos ≤ atUTCNanos) &&
          decide (located.value.header.sipUTCNanos ≤ atUTCNanos) then some band else none
    | _ => none).getLast?

def PriceBand.regularTwoSidedReading (band : PriceBand) : Nasdaq.Equity4.Rule4120.BandReading :=
  match band.cause with
  | .opening | .intraday | .restated | .reopening =>
      if 0 < band.low ∧ band.low ≤ band.high then .effective ⟨band.low, band.high⟩
      else .missingApplicableBands
  | _ => .missingApplicableBands

def regularBands (capture : ReceivedSlice) (symbol : Bytes) (atUTCNanos : Nat) :
    Nasdaq.Equity4.Rule4120.BandReading :=
  match capture.typed decode >>= (fun values => latestBandAt values symbol atUTCNanos) with
  | none => .missingApplicableBands
  | some band => band.regularTwoSidedReading

theorem suspended_band_is_not_inferred_to_be_inapplicable {band : PriceBand}
    (suspended : band.cause = .suspended) :
    band.regularTwoSidedReading = .missingApplicableBands := by
  simp [PriceBand.regularTwoSidedReading, suspended]

theorem unrecovered_utp_gap_leaves_applicable_band_missing {capture : ReceivedSlice}
    (missing : capture.received.prefix capture.firstSequence capture.stopBeforeSequence = none)
    (symbol : Bytes) (atUTCNanos : Nat) :
    regularBands capture symbol atUTCNanos = .missingApplicableBands := by
  have noTyped := receiver_gap_denies_typed_observation (decode := decode) missing
  simp [regularBands, noTyped]

def carryoverThreeActions (messages : List (Located Message)) (symbol : Bytes) :
    Option (Located SecurityAction × Located SecurityAction × Located SecurityAction) :=
  match (securityActions messages symbol).reverse with
  | resume :: quoting :: hold :: _ =>
      if resume.value.action = .tradeResumed ∧ quoting.value.action = .quoteOnly ∧
        hold.value.action = .halt ∧ hold.value.reason = text "MWC0" ∧
        hold.sequence < quoting.sequence ∧ quoting.sequence < resume.sequence then
        some (hold, quoting, resume)
      else none
  | _ => none

theorem carryover_has_a_strict_sequence {messages : List (Located Message)} {symbol : Bytes}
    {hold quoting resume : Located SecurityAction}
    (evidence : carryoverThreeActions messages symbol = some (hold, quoting, resume)) :
    hold.sequence < quoting.sequence ∧ quoting.sequence < resume.sequence := by
  unfold carryoverThreeActions at evidence
  split at evidence
  · rename_i last quotes halted _ _
    split at evidence
    · rename_i valid
      have same := Option.some.inj evidence
      have sameHold := congrArg Prod.fst same
      have sameQuotes := congrArg (fun actions => actions.2.1) same
      have sameResume := congrArg (fun actions => actions.2.2) same
      change halted = hold at sameHold
      change quotes = quoting at sameQuotes
      change last = resume at sameResume
      subst hold quoting resume
      exact valid.2.2.2.2
    · cases evidence
  · cases evidence

end UTP

universe s v d i
variable {Security : Type s} {OrderId : Security → Type v}

/-- Use the recovered AP view only for securities for which this UTP slice
is the selected source. Missing data remains a missing applicable band. -/
noncomputable def withRegularUTPBands (existing : Nasdaq.Equity4.Rule4120.MarketEvidence OrderId)
    (capture : ReceivedSlice) (usesThisRegularUTPFeed : Security → Bool)
    (symbolOf : Security → Bytes) (atUTCNanos : Nat)
    (receivedBeforeAction : Prop) : Nasdaq.Equity4.Rule4120.MarketEvidence OrderId := by
  classical
  let lookup (security : Security) : Nasdaq.Equity4.Rule4120.BandReading :=
    if usesThisRegularUTPFeed security then
      if capture.sessionAndCoverageCertified ∧ receivedBeforeAction then
        UTP.regularBands capture (symbolOf security) atUTCNanos
      else .missingApplicableBands
    else existing.bands security
  exact { existing with bands := lookup }

variable {Day : Type d} [LinearOrder Day]

structure ProcessorWitness (Day : Type d) (Security : Type s) where
  capture : ReceivedSlice
  /-- Calendar/time-zone bridge for UTC epoch fields, including overnight
  trading-date conventions. It has no default for an unestablished reading. -/
  utcToVenue : Nat → Option (MarketInstant Day)
  /-- Availability at the venue's declaration event, established independently
  of when the SIP published the observed frame. -/
  frameAvailableForDeclaration : Nat → Trigger Day → Prop
  symbolOf : Security → Bytes
  needsLevelThreeCarryover : Security → Prop

def ProcessorWitness.documentsTrigger (witness : ProcessorWitness Day Security) (trigger : Trigger Day) : Prop :=
  witness.capture.sessionAndCoverageCertified ∧
    ∃ messages, witness.capture.typed UTP.decode = some messages ∧
      ∃ breach ∈ UTP.marketBreaches none messages,
        breach.level = trigger.level ∧
        ∃ threshold, breach.thresholdsAtBreach = some threshold ∧ threshold.sequence < breach.sequence ∧
          trigger.observedIndex ≤ threshold.values.atLevel trigger.level ∧
          ∃ published crossed, witness.utcToVenue threshold.utcNanos = some published ∧
            witness.utcToVenue breach.utcNanos = some crossed ∧
            published.day = trigger.atTime.day ∧ crossed.day = trigger.atTime.day ∧
            published.notAfter crossed ∧ crossed.notAfter trigger.atTime ∧
            witness.frameAvailableForDeclaration threshold.sequence trigger ∧
            witness.frameAvailableForDeclaration breach.sequence trigger

def ProcessorWitness.documentsNasdaqResume (witness : ProcessorWitness Day Security) (security : Security)
    (effective : MarketInstant Day) : Prop :=
  witness.capture.sessionAndCoverageCertified ∧
    ∃ messages, witness.capture.typed UTP.decode = some messages ∧
      ∃ observed, (UTP.securityActions messages (witness.symbolOf security)).getLast? = some observed ∧
        observed.value.action = .tradeResumed ∧ witness.utcToVenue observed.value.effectiveUTCNanos = some effective

def ProcessorWitness.documentsLevelThreeLift (witness : ProcessorWitness Day Security)
    (effective : MarketInstant Day) : Prop :=
  witness.capture.sessionAndCoverageCertified ∧
    ∃ messages, witness.capture.typed UTP.decode = some messages ∧
      ∀ security, witness.needsLevelThreeCarryover security →
        ∃ hold quoting resume, UTP.carryoverThreeActions messages (witness.symbolOf security) =
            some (hold, quoting, resume) ∧
          ∃ held quoted resumed, witness.utcToVenue hold.value.effectiveUTCNanos = some held ∧
            witness.utcToVenue quoting.value.effectiveUTCNanos = some quoted ∧
            witness.utcToVenue resume.value.effectiveUTCNanos = some resumed ∧
            held.day = effective.day ∧ quoted.day = effective.day ∧ resumed.day = effective.day ∧
            14280 < held.secondET ∧ held.notAfter quoted ∧ quoted.notAfter resumed ∧ resumed.notAfter effective

namespace CQS

structure Receipt (Day : Type d) where
  time : MarketInstant Day
  bytes : Bytes

def marketReports : List (Receipt Day) → Option (List (MarketInstant Day × MarketStatus))
  | [] => some []
  | frame :: rest =>
      match decode frame.bytes with
      | .malformed => none
      | .unrelated => marketReports rest
      | .parsed message =>
          match marketReports rest with
          | none => none
          | some reports => some ((frame.time, message.status) :: reports)

structure Capture (Day : Type d) where
  receivedInFeedOrder : List (Receipt Day)
  sourceOrderCoverageAndReceiptClockCertified : Prop
  prefixAvailableForDeclaration : Trigger Day → Prop

def latestThresholds (history : List (MarketInstant Day × MarketStatus)) :
    Option (MarketInstant Day × Thresholds) :=
  (history.filterMap fun (time, status) =>
    match status with
    | .thresholds values => some (time, values)
    | .breached _ => none).getLast?

def Capture.documentsTrigger (capture : Capture Day) (trigger : Trigger Day) : Prop :=
  capture.sourceOrderCoverageAndReceiptClockCertified ∧ capture.prefixAvailableForDeclaration trigger ∧
    ∃ before after received thresholdReceived values,
      marketReports capture.receivedInFeedOrder = some (before ++ (received, .breached trigger.level) :: after) ∧
      (∀ time level, (time, .breached level) ∉ after) ∧
      latestThresholds before = some (thresholdReceived, values) ∧
      thresholdReceived.day = trigger.atTime.day ∧ received.day = trigger.atTime.day ∧
      thresholdReceived.notAfter trigger.atTime ∧ received.notAfter trigger.atTime ∧
      trigger.observedIndex ≤ values.atLevel trigger.level

theorem cqs_declaration_uses_latest_breach_in_certified_prefix {capture : Capture Day} {trigger : Trigger Day}
    (documented : capture.documentsTrigger trigger) :
    ∃ before after received,
      marketReports capture.receivedInFeedOrder = some (before ++ (received, .breached trigger.level) :: after) ∧
      ∀ time level, (time, .breached level) ∉ after := by
  obtain ⟨_, _, before, after, received, _, _, reports, latest, _⟩ := documented
  exact ⟨before, after, received, reports, latest⟩

theorem cqs_publication_cannot_replace_venue_availability {capture : Capture Day} {trigger : Trigger Day}
    (missing : ¬ capture.prefixAvailableForDeclaration trigger) :
    ¬ capture.documentsTrigger trigger :=
  fun documented => missing documented.2.1

end CQS

theorem utp_declaration_evidence_contains_a_processor_breach
    {witness : ProcessorWitness Day Security} {trigger : Trigger Day}
    (documented : witness.documentsTrigger trigger) :
    ∃ messages, witness.capture.typed UTP.decode = some messages ∧
      ∃ breach ∈ UTP.marketBreaches none messages, breach.level = trigger.level := by
  obtain ⟨_, messages, resolved, breach, fromPrefix, level, _⟩ := documented
  exact ⟨messages, resolved, breach, fromPrefix, level⟩

/-- Operational Nasdaq receives the breach from either processor. A CQS
capture verifies individual messages after CQS block extraction. UTP
security resumption evidence is selected on the Nasdaq-listing paths. -/
def withEitherSIPVolatilityEvidence {Input : Type i}
    (core : OpenSystem (Book Day OrderId) Input (Action Day OrderId))
    (observeUTP : Book Day OrderId → Input → ProcessorWitness Day Security)
    (observeCQS : Book Day OrderId → Input → CQS.Capture Day)
    (clock : Input → MarketInstant Day) : OpenSystem (Book Day OrderId) Input (Action Day OrderId) :=
  core.restrict fun before input action _ =>
    let utp := observeUTP before input
    match action with
    | .declare trigger => utp.documentsTrigger trigger ∨ (observeCQS before input).documentsTrigger trigger
    | .reopenNasdaqCross (security := security) .. | .reopenNasdaqWithoutCross security _ =>
        utp.documentsNasdaqResume security (clock input)
    | .liftLevelThree => utp.documentsLevelThreeLift (clock input)
    | _ => True

theorem dual_processor_declaration_cannot_proceed_without_either_evidence {Input : Type i}
    {core : OpenSystem (Book Day OrderId) Input (Action Day OrderId)}
    {observeUTP : Book Day OrderId → Input → ProcessorWitness Day Security}
    {observeCQS : Book Day OrderId → Input → CQS.Capture Day}
    {clock : Input → MarketInstant Day} {input : Input} {before after : Book Day OrderId}
    {trigger : Trigger Day}
    (utpMissing : ¬ (observeUTP before input).documentsTrigger trigger)
    (cqsMissing : ¬ (observeCQS before input).documentsTrigger trigger) :
    ¬ (withEitherSIPVolatilityEvidence core observeUTP observeCQS clock).step
      before input (.declare trigger) after :=
  fun step => step.2.elim utpMissing cqsMissing

end MarketMath.US.MarketData
