import MarketMath.Core.Ledger
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith

/-! # CNS allocation, buy-ins and settlement movements (NSCC Rule 11, Procedure VII)

NSCC Rules & Procedures, edition effective October 31, 2025:

* **Rule 11 § 1.** Settling trades in an issue are netted into a Short Position (owed to
  NSCC) or a Long Position (owed by NSCC). Positions that fail are carried forward and
  merged with later activity. NSCC stands between deliverer and receiver.
* **Procedure VII § E.4.** Securities received from shorts are allocated to longs by
  Priority Groups in descending order: (a) CNS Reorganization Sub-Account longs,
  (b) longs whose Buy-In Intent expires that day, (c) longs whose Buy-In Intent expires
  the following day, (d) longs against index receipt components, and (e) Standing
  Priority levels in descending sequence. In the day cycle, ties within a group go to the
  oldest position, and remaining ties to a daily random number.
* **Procedure VII § J.** A Member with a Long Position may transmit a Buy-In Intent on
  day `N`. The sum of successive intents may not exceed the Long Position. An Original
  Buy-In Intent has high priority from `N+1` and expires on `N+2`. A Buy-In Retransmittal
  Notice has high priority from `N` and expires on `N+1`. CNS Retransmittal Notices go to
  Members with Short Positions, oldest first, in aggregate at least the Buy-In Position,
  and no Member's Buy-In Liability exceeds the Buy-In Position or its Short Position. If
  the long falls below the Buy-In Position, the position is reduced. An unfilled
  position may be bought in only after the day-cycle allocation on the expiration date.

Allocation is the greedy fill along the priority order. The `i`-th long receives
`min dᵢ (supply - d₀ - ... - dᵢ₋₁)`. Proved:

* `fill_le_demand`, `allocated_total` (exactly `min supply demand` is delivered) and
  `allocated_le_supply`;
* `priority`: a long receives nothing until every long ahead of it is filled in full;
* `higher_group_filled_first`: in a list sorted by the Procedure VII key, a long in a
  strictly higher priority group or older position is filled before a later one gets a
  share;
* `buy_in_group_schedule` and `retransmittal_group_schedule`: an Original Buy-In Intent
  is in group (c) on `N+1` and group (b) on `N+2`. A retransmittal is in (c) on `N` and
  (b) on `N+1`;
* `greedy_notices_valid`: assigning Buy-In Liability greedily by age is a valid
  retransmittal when the total short covers the Buy-In Position;
* `cns_movement_balanced` and `nscc_position`: the day's receipts and deliveries are a
  balanced movement on the universal ledger. NSCC's own change is what it received minus
  what it delivered, which is zero when it allocates exactly what it received.
-/

namespace MarketMath.US.NSCC.CNSAllocation

open Finset

/-! ## Greedy allocation along a priority order -/

/-- Demand ahead of position `i`. -/
def ahead (demand : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ range i, demand k

/-- What the long at position `i` receives from `supply` units. -/
def fill (supply : ℕ) (demand : ℕ → ℕ) (i : ℕ) : ℕ := min (demand i) (supply - ahead demand i)

theorem ahead_succ (demand : ℕ → ℕ) (i : ℕ) : ahead demand (i + 1) = ahead demand i + demand i :=
  sum_range_succ _ _

theorem ahead_mono (demand : ℕ → ℕ) {i j : ℕ} (le : i ≤ j) : ahead demand i ≤ ahead demand j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [ahead_succ]; omega

theorem fill_le_demand (supply : ℕ) (demand : ℕ → ℕ) (i : ℕ) : fill supply demand i ≤ demand i :=
  min_le_left _ _

/-- Exactly `min supply (total demand)` is delivered to the first `n` longs. -/
theorem allocated_total (supply : ℕ) (demand : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, fill supply demand i = min supply (ahead demand n) := by
  induction n with
  | zero => simp [ahead]
  | succ n ih =>
    rw [sum_range_succ, ih, ahead_succ]
    unfold fill
    omega

theorem allocated_le_supply (supply : ℕ) (demand : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, fill supply demand i ≤ supply := by
  rw [allocated_total]
  exact min_le_left _ _

/-- **Priority.** A long receives nothing until every long ahead of it is filled in full. -/
theorem priority {supply : ℕ} {demand : ℕ → ℕ} {i j : ℕ} (earlier : i < j)
    (receives : 0 < fill supply demand j) : fill supply demand i = demand i := by
  have room : ahead demand j < supply := by
    unfold fill at receives
    omega
  have upTo := ahead_mono demand (Nat.succ_le_of_lt earlier)
  rw [ahead_succ] at upTo
  unfold fill
  omega

/-- With enough supply, every long is filled. -/
theorem complete_when_covered {supply : ℕ} {demand : ℕ → ℕ} {n i : ℕ}
    (covered : ahead demand n ≤ supply) (within : i < n) : fill supply demand i = demand i := by
  have upTo := ahead_mono demand (Nat.succ_le_of_lt within)
  rw [ahead_succ] at upTo
  unfold fill
  omega

/-! ## The Procedure VII ordering -/

inductive PriorityGroup
  | reorganization
  | buyInExpiringToday
  | buyInExpiringTomorrow
  | indexReceiptComponent
  | standing (level : ℕ)
  deriving DecidableEq

/-- Groups (a)–(d), then standing levels in descending sequence. -/
def PriorityGroup.tier : PriorityGroup → ℤ
  | .reorganization => 0
  | .buyInExpiringToday => 1
  | .buyInExpiringTomorrow => 2
  | .indexReceiptComponent => 3
  | .standing _ => 4

def PriorityGroup.level : PriorityGroup → ℤ
  | .standing level => level
  | _ => 0

structure LongPosition (Member : Type*) where
  member : Member
  group : PriorityGroup
  /-- Consecutive days long. -/
  age : ℕ
  /-- The daily random number. -/
  random : ℕ
  quantity : ℕ

/-- The day-cycle allocation key: smaller is allocated first. -/
def key {Member : Type*} (long : LongPosition Member) : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℕ :=
  toLex (long.group.tier, toLex (-long.group.level, toLex (-(long.age : ℤ), long.random)))

/-- A day-cycle allocation order. -/
def Ordered {Member : Type*} (longs : List (LongPosition Member)) : Prop :=
  longs.Pairwise fun a b => key a ≤ key b

def demandOf {Member : Type*} (longs : List (LongPosition Member)) (i : ℕ) : ℕ :=
  (longs[i]?.map (·.quantity)).getD 0

theorem index_lt_of_key_lt {Member : Type*} {longs : List (LongPosition Member)}
    (ordered : Ordered longs) {i j : ℕ} (hi : i < longs.length) (hj : j < longs.length)
    (keys : key longs[i] < key longs[j]) : i < j := by
  by_contra notBefore
  rcases (Nat.le_of_not_lt notBefore).lt_or_eq with after | same
  · exact absurd (List.pairwise_iff_getElem.mp ordered j i hj hi after) (not_le.mpr keys)
  · subst same
    exact lt_irrefl _ keys

/-- **Procedure VII § E.4.** A long that comes strictly earlier in the allocation key
is filled in full before a later one receives any securities. -/
theorem higher_group_filled_first {Member : Type*} {longs : List (LongPosition Member)}
    (ordered : Ordered longs) {supply i j : ℕ} (hi : i < longs.length) (hj : j < longs.length)
    (keys : key longs[i] < key longs[j]) (receives : 0 < fill supply (demandOf longs) j) :
    fill supply (demandOf longs) i = longs[i].quantity := by
  rw [priority (index_lt_of_key_lt ordered hi hj keys) receives]
  simp [demandOf, hi]

theorem buy_in_before_standing {Member : Type*} (a b : LongPosition Member)
    (buyIn : a.group = .buyInExpiringToday ∨ a.group = .buyInExpiringTomorrow) (level : ℕ)
    (standing : b.group = .standing level) : key a < key b := by
  unfold key
  rcases buyIn with h | h <;> simp [Prod.Lex.toLex_lt_toLex, h, standing, PriorityGroup.tier]

theorem older_first {Member : Type*} (a b : LongPosition Member) (same : a.group = b.group)
    (older : b.age < a.age) : key a < key b := by
  unfold key
  simp [Prod.Lex.toLex_lt_toLex, same, older]

/-! ## Buy-In Intents (Procedure VII § J) -/

inductive IntentKind | original | retransmittal
  deriving DecidableEq

structure BuyInIntent where
  kind : IntentKind
  /-- The business day `N` on which it is transmitted. -/
  submittedOn : ℕ
  position : ℕ

def BuyInIntent.expiresOn (intent : BuyInIntent) : ℕ :=
  match intent.kind with
  | .original => intent.submittedOn + 2
  | .retransmittal => intent.submittedOn + 1

def BuyInIntent.highPriorityFrom (intent : BuyInIntent) : ℕ :=
  match intent.kind with
  | .original => intent.submittedOn + 1
  | .retransmittal => intent.submittedOn

/-- The Procedure VII group of the intent's long on `day`, if it has high priority. -/
def BuyInIntent.groupOn (intent : BuyInIntent) (day : ℕ) : Option PriorityGroup :=
  if day = intent.expiresOn then some .buyInExpiringToday
  else if intent.highPriorityFrom ≤ day ∧ day + 1 = intent.expiresOn then some .buyInExpiringTomorrow
  else none

theorem buy_in_group_schedule (n position : ℕ) :
    let intent : BuyInIntent := ⟨.original, n, position⟩
    intent.groupOn n = none ∧ intent.groupOn (n + 1) = some .buyInExpiringTomorrow ∧
      intent.groupOn (n + 2) = some .buyInExpiringToday ∧ intent.groupOn (n + 3) = none := by
  simp [BuyInIntent.groupOn, BuyInIntent.expiresOn, BuyInIntent.highPriorityFrom]

theorem retransmittal_group_schedule (n position : ℕ) :
    let intent : BuyInIntent := ⟨.retransmittal, n, position⟩
    intent.groupOn n = some .buyInExpiringTomorrow ∧
      intent.groupOn (n + 1) = some .buyInExpiringToday ∧ intent.groupOn (n + 2) = none := by
  simp [BuyInIntent.groupOn, BuyInIntent.expiresOn, BuyInIntent.highPriorityFrom]

/-- Successive intents may not together exceed the Long Position. -/
def IntentsAdmissible (positions : List ℕ) (long : ℕ) : Prop := positions.sum ≤ long

/-- If the long falls below the Buy-In Position, the position is reduced to it. -/
def effectivePosition (position long : ℕ) : ℕ := min position long

theorem effective_position_bounded (position long : ℕ) :
    effectivePosition position long ≤ position ∧ effectivePosition position long ≤ long :=
  ⟨min_le_left _ _, min_le_right _ _⟩

theorem flat_long_removes_intent (position : ℕ) : effectivePosition position 0 = 0 :=
  Nat.min_zero _

/-- A buy-in may be executed only on the expiration date, after the day-cycle
allocation, and only for an unfilled position. -/
def MayExecute (intent : BuyInIntent) (day unfilled : ℕ) : Prop :=
  day = intent.expiresOn ∧ 0 < unfilled

theorem execution_only_at_expiry {intent : BuyInIntent} {day unfilled : ℕ}
    (allowed : MayExecute intent day unfilled) : day = intent.expiresOn := allowed.1

/-- Valid CNS Retransmittal Notices for a Buy-In Position against shorts (indexed oldest
first). Each liability is within the position and that Member's short, and the
aggregate covers the position. -/
def ValidNotices (position : ℕ) (shorts liability : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i, liability i ≤ position ∧ liability i ≤ shorts i) ∧ position ≤ ∑ i ∈ range n, liability i

/-- Greedy assignment by age is valid whenever the shorts cover the position. -/
theorem greedy_notices_valid {position n : ℕ} {shorts : ℕ → ℕ} (covered : position ≤ ahead shorts n) :
    ValidNotices position shorts (fill position shorts) n := by
  refine ⟨fun i => ⟨?_, fill_le_demand _ _ _⟩, ?_⟩
  · unfold fill
    omega
  · rw [allocated_total]
    omega

/-! ## Settlement movements on the universal ledger -/

open MarketMath.Core

variable {Holder : Type*} {Asset : Type*} {K : Type*} [AddCommGroup K] [DecidableEq Asset]

/-- Receipts from shorts into NSCC and deliveries from NSCC to longs, in one asset. -/
noncomputable def cnsMovement (asset : Asset) (nscc : Holder) (receipts deliveries : List (Holder × K)) :
    Positions Holder Asset K :=
  (receipts.map fun r => Positions.transfer asset r.1 nscc r.2).sum +
    (deliveries.map fun d => Positions.transfer asset nscc d.1 d.2).sum

theorem cns_movement_balanced (asset : Asset) (nscc : Holder) (receipts deliveries : List (Holder × K)) :
    cnsMovement asset nscc receipts deliveries ∈ Positions.balanced := by
  refine add_mem (list_sum_mem ?_) (list_sum_mem ?_) <;>
  · intro x mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact Positions.transfer_balanced _ _ _ _

omit [DecidableEq Asset] in
theorem transfer_at_target [DecidableEq Asset] [DecidableEq Holder] (asset : Asset) {source target : Holder}
    (distinct : source ≠ target) (amount : K) :
    Positions.transfer asset source target amount asset target = amount := by
  simp [Positions.transfer, distinct]

omit [DecidableEq Asset] in
theorem transfer_at_source [DecidableEq Asset] [DecidableEq Holder] (asset : Asset) {source target : Holder}
    (distinct : source ≠ target) (amount : K) :
    Positions.transfer asset source target amount asset source = -amount := by
  simp [Positions.transfer, Ne.symm distinct]

/-- NSCC's own change is what it received minus what it delivered. -/
theorem nscc_position [DecidableEq Holder] (asset : Asset) (nscc : Holder)
    (receipts deliveries : List (Holder × K))
    (notReceiver : ∀ r ∈ receipts, r.1 ≠ nscc) (notDeliverer : ∀ d ∈ deliveries, d.1 ≠ nscc) :
    cnsMovement asset nscc receipts deliveries asset nscc =
      (receipts.map (·.2)).sum - (deliveries.map (·.2)).sum := by
  have evalAt : ∀ (l : List (Positions Holder Asset K)),
      l.sum asset nscc = (l.map fun p => p asset nscc).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih => simp [List.sum_cons, ih]
  unfold cnsMovement
  rw [Pi.add_apply, Finsupp.add_apply, evalAt, evalAt, List.map_map, List.map_map]
  have r : (receipts.map ((fun p : Positions Holder Asset K => p asset nscc) ∘
      fun r => Positions.transfer asset r.1 nscc r.2)) = receipts.map (·.2) :=
    List.map_congr_left fun r mem => transfer_at_target asset (notReceiver r mem) r.2
  have d : (deliveries.map ((fun p : Positions Holder Asset K => p asset nscc) ∘
      fun d => Positions.transfer asset nscc d.1 d.2)) = deliveries.map (fun d => -d.2) :=
    List.map_congr_left fun d mem => transfer_at_source asset (Ne.symm (notDeliverer d mem)) d.2
  have neg : ∀ l : List (Holder × K), (l.map fun d => -d.2).sum = -(l.map (·.2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]
  rw [r, d, sub_eq_add_neg, neg]

/-- NSCC is flat when it allocates exactly what it received. -/
theorem nscc_flat [DecidableEq Holder] (asset : Asset) (nscc : Holder)
    (receipts deliveries : List (Holder × K))
    (notReceiver : ∀ r ∈ receipts, r.1 ≠ nscc) (notDeliverer : ∀ d ∈ deliveries, d.1 ≠ nscc)
    (allocatedAll : (deliveries.map (·.2)).sum = (receipts.map (·.2)).sum) :
    cnsMovement asset nscc receipts deliveries asset nscc = 0 := by
  rw [nscc_position asset nscc receipts deliveries notReceiver notDeliverer, allocatedAll, sub_self]

end MarketMath.US.NSCC.CNSAllocation
