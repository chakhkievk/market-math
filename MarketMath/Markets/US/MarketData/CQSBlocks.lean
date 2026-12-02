import MarketMath.Markets.US.MarketData.VolatilityReplay

/-! CQS Pillar v2.11b §§3–4. A replay window covers one multicast line
and one numbering epoch. Readiness, aggregation across lines and the
assignment of observed packets to that epoch belong to the capture. -/

namespace MarketMath.US.MarketData.CQS

open Wire Nasdaq.Equity4.Rule4121

structure Block where
  firstSequence : Nat
  retransmitted : Bool
  sipUTCNanos : Nat
  messages : List Bytes
  deriving DecidableEq

def blockChecksum (bytes : Bytes) : Nat :=
  ((bytes.take 18 ++ bytes.drop 20).foldl (fun sum byte => sum + byte.toNat) 0) % 65536

private def takeMessages : Nat → Bytes → Option (List Bytes)
  | 0, bytes =>
      if bytes.isEmpty || bytes == [0] then some [] else none
  | count + 1, bytes =>
      let size := unsignedAt bytes 0 2
      if 26 ≤ size ∧ size ≤ bytes.length then do
        let rest ← takeMessages count (bytes.drop size)
        pure (bytes.take size :: rest)
      else none

def decodeBlock (bytes : Bytes) : Option Block := do
  let length := bytes.length
  let count := unsignedAt bytes 9 1
  let nanos := unsignedAt bytes 14 4
  if !(20 ≤ length && length ≤ 1000 && length % 2 == 0 &&
      bytes[0]? == some 2 && length == unsignedAt bytes 1 2 &&
      has bytes 3 'Q' && (has bytes 4 'O' || has bytes 4 'V') &&
      0 < count && nanos < 1000000000 && blockChecksum bytes == unsignedAt bytes 18 2) then none else
    let messages ← takeMessages count (bytes.drop 20)
    if messages.any (fun frame => has frame 2 'C' && (count != 1 || frame.length != 26)) then none else
      pure ⟨unsignedAt bytes 5 4, has bytes 4 'V', unsignedAt bytes 10 4 * 1000000000 + nanos, messages⟩

universe d
variable {Day : Type d}

structure BlockReceipt (Day : Type d) where
  bytes : Bytes
  time : MarketInstant Day
  requested : Nat → Bool

abbrev TimedFrames (Day : Type d) := Nat → Option (Receipt Day)

def remember (frames : TimedFrames Day) (time : MarketInstant Day) (wanted : Nat → Bool)
    (sequence : Nat) : List Bytes → Option (TimedFrames Day)
  | [] => some frames
  | bytes :: rest =>
      if !wanted sequence then remember frames time wanted (sequence + 1) rest else
        match frames sequence with
        | some stored =>
            if stored.bytes = bytes then remember frames time wanted (sequence + 1) rest else none
        | none =>
            let next := fun slot => if slot = sequence then some ⟨time, bytes⟩ else frames slot
            remember next time wanted (sequence + 1) rest

private def isControl (block : Block) (kind : Char) : Bool :=
  match block.messages with
  | [frame] => has frame 2 'C' && has frame 3 kind
  | _ => false

/-- Line-integrity notices do not consume a sequence slot. Start, end, reset
and disaster-recovery markers cannot belong to a single ordinary window.
The first arrival is kept when a requested retransmission repeats a frame. -/
def acceptBlock (frames : TimedFrames Day) (incoming : BlockReceipt Day) (block : Block) :
    Option (TimedFrames Day) :=
  if isControl block 'T' then
    if block.retransmitted then none else some frames
  else if ['A', 'L', 'P', 'Z'].any (isControl block) then none
  else if block.firstSequence = 0 ∨ block.firstSequence + block.messages.length > 4294967296 then none
  else
    remember frames incoming.time (if block.retransmitted then incoming.requested else fun _ => true)
      block.firstSequence block.messages

def blockPrefix (first stop : Nat) (arrivals : List (BlockReceipt Day)) : Option (List (Receipt Day)) :=
  if 0 < first ∧ first ≤ stop ∧ stop ≤ 4294967296 then do
    let frames : TimedFrames Day ← arrivals.foldlM (fun frames incoming =>
      match decodeBlock incoming.bytes with
      | none => none
      | some block => acceptBlock frames incoming block) (fun _ => none)
    (List.range (stop - first)).mapM fun offset => frames (first + offset)
  else none

def captureFromBlocks (first stop : Nat) (arrivals : List (BlockReceipt Day))
    (certifiedLineEpochExtentArrivalAndClock : Prop)
    (available : Trigger Day → Prop) : Capture Day :=
  match blockPrefix first stop arrivals with
  | none => ⟨[], False, fun _ => False⟩
  | some frames => ⟨frames, certifiedLineEpochExtentArrivalAndClock, available⟩

theorem conflicting_sequence_cannot_be_replayed {frames : TimedFrames Day} {time : MarketInstant Day}
    {wanted : Nat → Bool} {sequence : Nat} {bytes : Bytes} {rest : List Bytes} {stored : Receipt Day}
    (requested : wanted sequence = true) (existsAt : frames sequence = some stored)
    (different : stored.bytes ≠ bytes) :
    remember frames time wanted sequence (bytes :: rest) = none := by
  simp [remember, requested, existsAt, different]

theorem missing_block_prefix_cannot_authorize_declaration [LinearOrder Day]
    {first stop : Nat} {arrivals : List (BlockReceipt Day)}
    {certified : Prop} {trigger : Trigger Day} {available : Trigger Day → Prop}
    (missing : blockPrefix first stop arrivals = none) :
    ¬ (captureFromBlocks first stop arrivals certified available).documentsTrigger trigger := by
  simp [captureFromBlocks, missing, Capture.documentsTrigger]

end MarketMath.US.MarketData.CQS
