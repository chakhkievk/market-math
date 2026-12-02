import MarketMath.Information.WireBytes

/-! Nasdaq MoldUDP64 v1.00 downstream framing and the received prefix of a
single authorized feed session. Redundant physical lines require an
independently established common stream identity. -/

namespace MarketMath.MoldUDP64

open Wire

inductive Payload
  | messages (body : List Bytes)
  | heartbeat
  | endOfSession
  deriving DecidableEq

structure Packet where
  session : Bytes
  firstSequence : Nat
  payload : Payload
  deriving DecidableEq

def takeBlocks : Nat → Bytes → Option (List Bytes)
  | 0, bytes => if bytes.isEmpty then some [] else none
  | count + 1, bytes =>
      let size := unsignedAt bytes 0 2
      if size + 2 ≤ bytes.length then do
        let rest ← takeBlocks count (bytes.drop (size + 2))
        pure (slice bytes 2 size :: rest)
      else none

def decode (bytes : Bytes) : Option Packet := do
  if bytes.length < 20 then none else
    let session := bytes.take 10
    let first := unsignedAt bytes 10 8
    let count := unsignedAt bytes 18 2
    let body := bytes.drop 20
    if count = 0 then
      if body.isEmpty then some ⟨session, first, .heartbeat⟩ else none
    else if count = 65535 then
      if body.isEmpty then some ⟨session, first, .endOfSession⟩ else none
    else do
      let messages ← takeBlocks count body
      pure ⟨session, first, .messages messages⟩

def Packet.sequenceAfter (packet : Packet) : Nat :=
  match packet.payload with
  | .messages messages => packet.firstSequence + messages.length
  | .heartbeat | .endOfSession => packet.firstSequence

def Frames := Nat → Option Bytes

def addMessages (frames : Frames) (sequence : Nat) : List Bytes → Option Frames
  | [] => some frames
  | body :: rest =>
      let next := fun atSeq => if atSeq = sequence then some body else frames atSeq
      match frames sequence with
      | some observed =>
          if observed = body then addMessages frames (sequence + 1) rest else none
      | none => addMessages next (sequence + 1) rest

theorem conflicting_duplicate_cannot_enter_frames {frames : Frames} {sequence : Nat}
    {body observed : Bytes} {rest : List Bytes}
    (stored : frames sequence = some observed) (different : observed ≠ body) :
    addMessages frames sequence (body :: rest) = none := by
  simp [addMessages, stored, different]

structure Receiver where
  session : Bytes
  frames : Frames
  advertisedNext : Nat
  endedAt : Option Nat

def Receiver.empty (session : Bytes) : Receiver := ⟨session, fun _ => none, 0, none⟩

/-- Retransmissions may fill earlier slots after an end marker. A conflicting
end marker or a packet outside the established session fails the merge. -/
def Receiver.accept (receiver : Receiver) (packet : Packet) : Option Receiver :=
  if packet.session ≠ receiver.session then none
  else if (receiver.endedAt.isSome && decide (receiver.endedAt.getD 0 < packet.sequenceAfter)) then none
  else
    let advertised := max receiver.advertisedNext packet.sequenceAfter
    match packet.payload with
    | .heartbeat => some {receiver with advertisedNext := advertised}
    | .endOfSession =>
        if receiver.advertisedNext ≤ packet.firstSequence ∧
          (receiver.endedAt = none ∨ receiver.endedAt = some packet.firstSequence) then
          some {receiver with advertisedNext := advertised, endedAt := some packet.firstSequence}
        else none
    | .messages messages => do
        let frames ← addMessages receiver.frames packet.firstSequence messages
        pure {receiver with frames := frames, advertisedNext := advertised}

theorem heartbeat_cannot_supply_a_missing_frame {receiver next : Receiver} {packet : Packet}
    (heartbeat : packet.payload = .heartbeat) (accepted : receiver.accept packet = some next) :
    next.frames = receiver.frames := by
  unfold Receiver.accept at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · rw [heartbeat] at accepted
      have same := Option.some.inj accepted
      rw [← same]

def Receiver.prefix (receiver : Receiver) (first stop : Nat) : Option (List Bytes) :=
  if first ≤ stop then
    (List.range (stop - first)).mapM fun offset => receiver.frames (first + offset)
  else none

theorem missing_frame_prevents_singleton_prefix {receiver : Receiver} {sequence : Nat}
    (missing : receiver.frames sequence = none) :
    receiver.prefix sequence (sequence + 1) = none := by
  simp [Receiver.prefix, missing, Nat.add_sub_cancel_left]

end MarketMath.MoldUDP64
