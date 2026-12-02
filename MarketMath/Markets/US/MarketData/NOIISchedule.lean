import MarketMath.Information.WireBytes

/-! # NOII publication schedule and message (TotalView-ITCH 5.0 § 1.6)

The specification (revision of April 28, 2023):

* Net Order Imbalance Indicators are disseminated from 9:25 for the Opening Cross and
  from 15:50 for the Closing Cross;
* every 10 seconds between 9:25 and 9:28 and between 15:50 and 15:55;
* every second between 9:28 and 9:30 and between 15:55 and 16:00;
* Extended Trading Close messages from 16:00 to 16:05 at five-second intervals.

A publication **cycle** starts at a whole second after midnight. The schedules below list
the cycle seconds, and `mem_openingSchedule` and `mem_closingSchedule` characterise them
arithmetically. The 50-byte `I` message is decoded by `decodeImbalance`.
-/

namespace MarketMath.US.MarketData.NOII

open Wire

/-- 9:25:00, 9:25:10, ..., 9:27:50, then 9:28:00, 9:28:01, ..., 9:29:59. -/
def openingSchedule : List ℕ :=
  (List.range 18).map (fun k => 33900 + 10 * k) ++ (List.range 120).map (fun k => 34080 + k)

/-- 15:50:00, ..., 15:54:50 every ten seconds, then 15:55:00, ..., 15:59:59. -/
def closingSchedule : List ℕ :=
  (List.range 30).map (fun k => 57000 + 10 * k) ++ (List.range 300).map (fun k => 57300 + k)

/-- 16:00:05, 16:00:10, ..., 16:05:00. -/
def extendedCloseSchedule : List ℕ := (List.range 60).map (fun k => 57605 + 5 * k)

theorem mem_openingSchedule (t : ℕ) :
    t ∈ openingSchedule ↔
      (33900 ≤ t ∧ t < 34080 ∧ (t - 33900) % 10 = 0) ∨ (34080 ≤ t ∧ t < 34200) := by
  simp only [openingSchedule, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨k, lt, rfl⟩ | ⟨k, lt, rfl⟩) <;> omega
  · rintro (h | h)
    · exact Or.inl ⟨(t - 33900) / 10, by omega, by omega⟩
    · exact Or.inr ⟨t - 34080, by omega, by omega⟩

theorem mem_closingSchedule (t : ℕ) :
    t ∈ closingSchedule ↔
      (57000 ≤ t ∧ t < 57300 ∧ (t - 57000) % 10 = 0) ∨ (57300 ≤ t ∧ t < 57600) := by
  simp only [closingSchedule, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨k, lt, rfl⟩ | ⟨k, lt, rfl⟩) <;> omega
  · rintro (h | h)
    · exact Or.inl ⟨(t - 57000) / 10, by omega, by omega⟩
    · exact Or.inr ⟨t - 57300, by omega, by omega⟩

theorem mem_extendedCloseSchedule (t : ℕ) :
    t ∈ extendedCloseSchedule ↔ 57605 ≤ t ∧ t ≤ 57900 ∧ (t - 57605) % 5 = 0 := by
  simp only [extendedCloseSchedule, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, lt, rfl⟩; omega
  · intro h; exact ⟨(t - 57605) / 5, by omega, by omega⟩

/-- The first closing cycle at or after 15:55 is 15:55:00. -/
theorem first_closing_cycle_after_1555 :
    (closingSchedule.filter (57300 ≤ ·)).head? = some 57300 := by decide

/-! ## The `I` message -/

structure Imbalance where
  /-- Nanoseconds since midnight. -/
  timestamp : ℕ
  paired : ℕ
  imbalance : ℕ
  direction : UInt8
  stock : Bytes
  farPrice : ℕ
  nearPrice : ℕ
  referencePrice : ℕ
  crossType : UInt8
  variation : UInt8
  deriving DecidableEq

def decodeImbalance (message : Bytes) : Decode Imbalance :=
  if message[0]? ≠ some (ascii 'I') then .unrelated
  else if message.length ≠ 50 then .malformed
  else .parsed
    { timestamp := unsignedAt message 5 6
      paired := unsignedAt message 11 8
      imbalance := unsignedAt message 19 8
      direction := message[27]?.getD 0
      stock := withoutRightPadding (slice message 28 8)
      farPrice := unsignedAt message 36 4
      nearPrice := unsignedAt message 40 4
      referencePrice := unsignedAt message 44 4
      crossType := message[48]?.getD 0
      variation := message[49]?.getD 0 }

/-- The cycle second and cross type of a decoded `I` message. -/
def cycleOf (message : Bytes) : Option (ℕ × Char) :=
  match decodeImbalance message with
  | .parsed record => some (record.timestamp / 1000000000, Char.ofNat record.crossType.toNat)
  | _ => none

end MarketMath.US.MarketData.NOII
