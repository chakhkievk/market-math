import MarketMath.Markets.US.MarketData.ItchBook

/-! Nasdaq OUCH 5.0, October 2025 edition. The application message
is obtained from an ordered, authenticated host-to-client capture.
User reference numbers are scoped to a logical account and channel. -/

namespace MarketMath.US.MarketData.OUCH

open Wire

structure TagValue where
  tag : Nat
  value : Bytes
  deriving DecidableEq

private def takeOptions : Nat → Bytes → Option (List TagValue)
  | 0, bytes => if bytes.isEmpty then some [] else none
  | fuel + 1, bytes =>
      if bytes.isEmpty then some [] else
        let length := unsignedAt bytes 0 1
        if length = 0 ∨ length + 1 > bytes.length then none else do
          let rest ← takeOptions fuel (bytes.drop (length + 1))
          pure (⟨unsignedAt bytes 1 1, slice bytes 2 (length - 1)⟩ :: rest)

def decodeOptions (frame : Bytes) (base : Nat) (allowAbsent : Bool) : Option (List TagValue) :=
  if allowAbsent && frame.length == base then some [] else
    let remaining := frame.drop (base + 2)
    if base + 2 ≤ frame.length ∧ remaining.length = unsignedAt frame base 2 then
      takeOptions remaining.length remaining
    else none

def optionNumber (options : List TagValue) (tag width : Nat) : Option (Option Nat) :=
  match options.filter (fun field => field.tag == tag) with
  | [] => some none
  | [field] => if field.value.length = width then some (some (unsigned field.value)) else none
  | _ => none

structure RequestKey where
  channel : Nat
  userReference : Nat
  deriving DecidableEq

structure Acknowledgement where
  previousUserReference : Option Nat
  exchangeReference : Nat
  symbol : Bytes
  side : UInt8
  shares : Nat
  price : Rat
  display : UInt8
  live : Bool
  deriving DecidableEq

structure Execution where
  shares : Nat
  price : Rat
  liquidityCode : UInt8
  matchNumber : Nat
  deriving DecidableEq

inductive Event
  | acknowledged (order : Acknowledgement)
  | priority (newExchangeReference : Nat) (price : Rat) (display : UInt8)
  | restated (reason : UInt8) (secondaryReference displayedShares : Option Nat) (displayedPrice : Option Rat)
  | executed (execution : Execution)
  | brokenTrade (matchNumber : Nat) (reason : UInt8) (clientId : Bytes)
  deriving DecidableEq

structure Message where
  nanosSinceMidnight : Nat
  user : RequestKey
  event : Event
  options : List TagValue
  deriving DecidableEq

private def decodeKnown (data : Bytes) (base userOffset : Nat) (allowAbsent : Bool)
    (event : List TagValue → Option Event) : Decode Message :=
  match (do
    let options ← decodeOptions data base allowAbsent
    let detail ← event options
    let channel ← optionNumber options 28 1
    pure (Message.mk (unsignedAt data 1 8) ⟨channel.getD 0, unsignedAt data userOffset 4⟩ detail options)) with
  | none => .malformed
  | some message => .parsed message

def decodeExecutionMessage (data : Bytes) : Decode Message :=
  if data.isEmpty then .malformed else
    let read := unsignedAt data
    let byte := fun offset => data[offset]?.getD 0
    let price := fun offset => priceAt data offset 8 4
    if has data 0 'A' ∨ has data 0 'U' then
      let replacing := has data 0 'U'
      let shift := if replacing then 4 else 0
      let orderState := byte (47 + shift)
      let event := if orderState = ascii 'L' ∨ orderState = ascii 'D' then
        some (.acknowledged ⟨if replacing then some (read 9 4) else none, read (36 + shift) 8,
          withoutRightPadding (slice data (18 + shift) 8), byte (13 + shift), read (14 + shift) 4,
          price (26 + shift), byte (35 + shift), orderState == ascii 'L'⟩)
        else none
      decodeKnown data (62 + shift) (9 + shift) false (fun _ => event)
    else if has data 0 'T' then
      decodeKnown data 30 9 true (fun _ => some (.priority (read 22 8) (price 13) (byte 21)))
    else if has data 0 'R' then
      decodeKnown data 14 9 false fun options =>
        if has data 13 'R' ∨ has data 13 'P' then do
          let reference ← optionNumber options 1 8
          let shares ← optionNumber options 22 4
          let displayedPrice ← optionNumber options 23 8
          pure (.restated (byte 13) reference shares (displayedPrice.map fun value => (value : Rat) / 10000))
        else none
    else if has data 0 'E' then
      decodeKnown data 34 9 false (fun _ => some (.executed ⟨read 13 4, price 17, byte 25, read 26 8⟩))
    else if has data 0 'B' then
      decodeKnown data 36 9 true fun _ =>
        some (.brokenTrade (read 13 8) (byte 21) (withoutRightPadding (slice data 22 14)))
    else .unrelated

structure ObservedExecution where
  sequence : Nat
  user : RequestKey
  nanosSinceMidnight : Nat
  fill : Execution
  deriving DecidableEq

structure AccountCapture (Day Account : Type*) where
  date : Day
  account : Account
  firstSequence : Nat
  frames : List Bytes
  orderedAndAuthenticated : Prop

def executions (messages : List (Located Message)) : List ObservedExecution :=
  messages.filterMap fun ⟨sequence, message⟩ =>
    match message.event with
    | .executed fill => some ⟨sequence, message.user, message.nanosSinceMidnight, fill⟩
    | _ => none

def AccountCapture.documentsExecution {Day Account : Type*} (capture : AccountCapture Day Account)
    (observed : ObservedExecution) : Prop :=
  capture.orderedAndAuthenticated ∧
    ∃ messages, decodePrefix decodeExecutionMessage capture.firstSequence capture.frames = some messages ∧
      observed ∈ executions messages

structure PublishedReferences where
  symbol : Bytes
  primary : Nat
  secondary : Option Nat
  deriving DecidableEq

/-- Correlation uses the latest acknowledgement or priority update and the
latest positive secondary-reference assertion under that version. A
restatement without an alias cannot independently certify an earlier alias. -/
def updatePublishedReferences (user : RequestKey) (current : Option PublishedReferences)
    (message : Message) : Option PublishedReferences :=
  match message.event with
  | .acknowledged order =>
      if message.user = user then
        if order.live then some ⟨order.symbol, order.exchangeReference, none⟩ else none
      else if message.user.channel = user.channel ∧ order.previousUserReference = some user.userReference then none
      else current
  | .priority newReference .. =>
      if message.user = user then current.map fun known => { known with primary := newReference, secondary := none }
      else current
  | .restated _ secondary _ _ =>
      if message.user = user then current.map fun known => { known with secondary := secondary }
      else current
  | _ => current

def publishedReferencesBefore (messages : List (Located Message)) (sequence : Nat) (user : RequestKey) :
    Option PublishedReferences :=
  ((messages.filter fun item => item.sequence < sequence).map Located.value).foldl
    (updatePublishedReferences user) none

def AccountCapture.bindsDisplayedExecution {Day Account : Type*} (capture : AccountCapture Day Account)
    (observed : ObservedExecution) (displayed : ITCH.DisplayedFill) (sameVenueDateAndMatch : Prop) : Prop :=
  capture.orderedAndAuthenticated ∧ sameVenueDateAndMatch ∧
    ∃ messages, decodePrefix decodeExecutionMessage capture.firstSequence capture.frames = some messages ∧
      observed ∈ executions messages ∧
      ∃ refs, publishedReferencesBefore messages observed.sequence observed.user = some refs ∧
        (displayed.reference = refs.primary ∨ some displayed.reference = refs.secondary) ∧
        displayed.identity.symbol = refs.symbol ∧ displayed.matchNumber = observed.fill.matchNumber ∧
        displayed.amount = observed.fill.shares ∧ displayed.executionPrice = observed.fill.price

theorem priority_update_retires_earlier_secondary_reference (prior : PublishedReferences)
    (user : RequestKey) (time newReference : Nat) (price : Rat) (display : UInt8) :
    updatePublishedReferences user (some prior) ⟨time, user, .priority newReference price display, []⟩ =
      some ⟨prior.symbol, newReference, none⟩ := by
  simp [updatePublishedReferences]

theorem matched_displayed_execution_has_private_match_number {Day Account : Type*}
    {capture : AccountCapture Day Account} {observed : ObservedExecution}
    {displayed : ITCH.DisplayedFill} {sameVenueDateAndMatch : Prop}
    (bound : capture.bindsDisplayedExecution observed displayed sameVenueDateAndMatch) :
    capture.documentsExecution observed ∧ displayed.matchNumber = observed.fill.matchNumber ∧
      displayed.amount = observed.fill.shares ∧ displayed.executionPrice = observed.fill.price := by
  obtain ⟨auth, _, messages, decoded, member, _, _, _, _, matchAgrees, amountAgrees, priceAgrees⟩ := bound
  exact ⟨⟨auth, messages, decoded, member⟩, matchAgrees, amountAgrees, priceAgrees⟩

theorem ouch_capture_cannot_document_execution_without_authentication {Day Account : Type*}
    {capture : AccountCapture Day Account} {observed : ObservedExecution}
    (unauthenticated : ¬ capture.orderedAndAuthenticated) : ¬ capture.documentsExecution observed := by
  exact fun documented => unauthenticated documented.1

end MarketMath.US.MarketData.OUCH
