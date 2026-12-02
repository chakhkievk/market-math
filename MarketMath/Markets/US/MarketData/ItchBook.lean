import MarketMath.Markets.US.MarketData.ItchOrders

/-! Ordered replay of the ITCH displayed book for one selected day. A
retired reference remains occupied for uniqueness checks. Order and match
numbers index different objects. A broken trade does not restore display. -/

namespace MarketMath.US.MarketData.ITCH

open Wire Nasdaq.Equity4.Rule4757

structure DisplayedIdentity where
  locate : Nat
  symbol : Bytes
  side : Side
  attribution : Option Bytes
  deriving DecidableEq

structure DisplayedOrder where
  identity : DisplayedIdentity
  shares : Nat
  price : Rat

inductive Slot
  | live (order : DisplayedOrder)
  | retired

structure DisplayBook where
  directoryAt : Nat → Option Directory
  locateOf : Bytes → Option Nat
  referenceAt : Nat → Option Slot

def DisplayBook.empty : DisplayBook := ⟨fun _ => none, fun _ => none, fun _ => none⟩

def DisplayBook.liveAt (state : DisplayBook) (reference : Nat) : Option DisplayedOrder :=
  match state.referenceAt reference with
  | some (.live order) => some order
  | _ => none

def DisplayBook.sharesAt (state : DisplayBook) (reference : Nat) : Nat :=
  (state.liveAt reference).elim 0 (·.shares)

def DisplayBook.withSlot (state : DisplayBook) (reference : Nat) (slot : Slot) : DisplayBook :=
  { state with referenceAt := fun key => if key = reference then some slot else state.referenceAt key }

def DisplayBook.namesSymbol (state : DisplayBook) (locate : Nat) (symbol : Bytes) : Bool :=
  match state.directoryAt locate with
  | none => false
  | some directory => directory.symbol == symbol

def DisplayBook.register (state : DisplayBook) (locate : Nat) (directory : Directory) : Option DisplayBook :=
  let matchesLocate := match state.directoryAt locate with
    | none => true
    | some previous => previous.symbol == directory.symbol
  let matchesSymbol := match state.locateOf directory.symbol with
    | none => true
    | some previous => previous == locate
  if locate = 0 ∨ directory.symbol = [] ∨ ¬ (matchesLocate && matchesSymbol) then none else
    some { state with
      directoryAt := fun key => if key = locate then some directory else state.directoryAt key
      locateOf := fun symbol => if symbol = directory.symbol then some locate else state.locateOf symbol }

def DisplayBook.add (state : DisplayBook) (locate : Nat) (addition : AddOrder) : Option DisplayBook :=
  if !state.namesSymbol locate addition.symbol || (state.referenceAt addition.reference).isSome ||
      addition.shares == 0 then none
  else some (state.withSlot addition.reference (.live
    ⟨⟨locate, addition.symbol, addition.side, addition.attribution⟩, addition.shares, addition.price⟩))

def DisplayBook.reduce (state : DisplayBook) (locate reference shares : Nat) :
    Option (DisplayBook × DisplayedOrder × Nat) := do
  let prior ← state.liveAt reference
  if prior.identity.locate ≠ locate ∨ shares = 0 ∨ prior.shares < shares then none else
    let remaining := prior.shares - shares
    let slot := if remaining = 0 then .retired else .live { prior with shares := remaining }
    pure (state.withSlot reference slot, prior, remaining)

def DisplayBook.erase (state : DisplayBook) (locate reference : Nat) : Option DisplayBook := do
  let prior ← state.liveAt reference
  if prior.identity.locate = locate then some (state.withSlot reference .retired) else none

def DisplayBook.replace (state : DisplayBook) (locate : Nat) (change : Replacement) : Option DisplayBook := do
  let prior ← state.liveAt change.previous
  if prior.identity.locate ≠ locate ∨ (state.referenceAt change.next).isSome ∨ change.shares = 0 then none else
    let removed := state.withSlot change.previous .retired
    pure (removed.withSlot change.next (.live { prior with shares := change.shares, price := change.price }))

structure DisplayedFill where
  reference : Nat
  identity : DisplayedIdentity
  matchNumber : Nat
  priorDisplayed : Nat
  amount : Nat
  remainingDisplayed : Nat
  executionPrice : Rat
  printable : Bool
  deriving DecidableEq

inductive PublicTradeNotice
  | displayed (fill : DisplayedFill)
  | nonDisplayed (trade : NonDisplayedTrade)
  | cross (trade : CrossTrade)
  | brokenTrade (matchNumber : Nat)
  deriving DecidableEq

def DisplayBook.observe (state : DisplayBook) (message : OrderMessage) :
    Option (DisplayBook × Option PublicTradeNotice) :=
  let locate := message.header.locate
  match message.event with
  | .directory directory => (state.register locate directory).map (·, none)
  | .add addition => (state.add locate addition).map (·, none)
  | .execute execution =>
      (state.reduce locate execution.reference execution.shares).map fun (next, prior, remaining) =>
        let (price, printable) := execution.explicitPriceAndPrintable.getD (prior.price, true)
        (next, some (.displayed ⟨execution.reference, prior.identity, execution.matchNumber, prior.shares,
          execution.shares, remaining, price, printable⟩))
  | .cancel reference shares => (state.reduce locate reference shares).map fun (next, _, _) => (next, none)
  | .delete reference => (state.erase locate reference).map (·, none)
  | .replace change => (state.replace locate change).map (·, none)
  | .nonDisplayed trade =>
      if state.namesSymbol locate trade.symbol then some (state, some (.nonDisplayed trade)) else none
  | .cross trade =>
      if state.namesSymbol locate trade.symbol then some (state, some (.cross trade)) else none
  | .brokenTrade matchNumber => some (state, some (.brokenTrade matchNumber))

structure ObservedTradeNotice where
  header : Header
  notice : PublicTradeNotice
  deriving DecidableEq

structure DisplayReplay where
  finalBook : DisplayBook
  notices : List (Located ObservedTradeNotice)

def replayDisplay (initial : DisplayBook) (messages : List (Located OrderMessage)) : Option DisplayReplay := do
  let (finalBook, reversed) ← messages.foldlM
    (fun (state, notices) (located : Located OrderMessage) => do
      let (updated, notice) ← state.observe located.value
      let next := match notice with
        | none => notices
        | some observed => ⟨located.sequence, ⟨located.value.header, observed⟩⟩ :: notices
      pure (updated, next)) (initial, [])
  pure ⟨finalBook, reversed.reverse⟩

def ReceivedDisplay (initial : DisplayBook) (capture : ReceivedSlice) (result : DisplayReplay) : Prop :=
  capture.sessionAndCoverageCertified ∧
    ∃ messages, capture.typed decodeOrderMessage = some messages ∧ replayDisplay initial messages = some result

theorem live_display_reduction_conserves_shares {state next : DisplayBook} {locate reference shares remaining : Nat}
    {prior : DisplayedOrder} (reduced : state.reduce locate reference shares = some (next, prior, remaining)) :
    state.liveAt reference = some prior ∧ 0 < shares ∧ Debits prior.shares shares remaining ∧
      next.sharesAt reference = remaining ∧
      ∀ other, other ≠ reference → next.referenceAt other = state.referenceAt other := by
  cases live : state.liveAt reference with
  | none => simp [DisplayBook.reduce, live] at reduced
  | some found =>
    by_cases invalid : found.identity.locate ≠ locate ∨ shares = 0 ∨ found.shares < shares
    · simp [DisplayBook.reduce, live, invalid] at reduced
    · simp [DisplayBook.reduce, live, invalid] at reduced
      obtain ⟨rfl, rfl, rfl⟩ := reduced
      refine ⟨rfl, by omega, ?_, ?_, ?_⟩
      · exact Nat.sub_add_cancel (by omega)
      · by_cases exhausted : found.shares - shares = 0
        · simp [DisplayBook.sharesAt, DisplayBook.liveAt, DisplayBook.withSlot, exhausted]
        · simp [DisplayBook.sharesAt, DisplayBook.liveAt, DisplayBook.withSlot, exhausted]
      · intro other different
        simp [DisplayBook.withSlot, different]

theorem retired_reference_cannot_be_added_again {state : DisplayBook} {locate : Nat} {order : AddOrder}
    (retired : state.referenceAt order.reference = some .retired) :
    state.add locate order = none := by
  simp [DisplayBook.add, retired]

theorem displayed_execution_reports_exact_debit {state next : DisplayBook} {clock : Header}
    {execution : OrderExecution} {fill : DisplayedFill}
    (observed : state.observe ⟨clock, .execute execution⟩ = some (next, some (.displayed fill))) :
    fill.reference = execution.reference ∧ fill.amount = execution.shares ∧
      Debits fill.priorDisplayed fill.amount fill.remainingDisplayed ∧
      next.sharesAt fill.reference = fill.remainingDisplayed := by
  cases reduced : state.reduce clock.locate execution.reference execution.shares with
  | none => simp [DisplayBook.observe, reduced] at observed
  | some report =>
    obtain ⟨updated, prior, remaining⟩ := report
    rcases explicit : execution.explicitPriceAndPrintable with _ | ⟨price, printable⟩ <;>
      simp [DisplayBook.observe, reduced, explicit] at observed <;>
      obtain ⟨rfl, rfl⟩ := observed <;>
      exact ⟨rfl, rfl, (live_display_reduction_conserves_shares reduced).2.2.1,
        (live_display_reduction_conserves_shares reduced).2.2.2.1⟩

theorem display_trade_break_does_not_restore_shares (state : DisplayBook) (clock : Header) (matchNumber : Nat) :
    state.observe ⟨clock, .brokenTrade matchNumber⟩ = some (state, some (.brokenTrade matchNumber)) :=
  rfl

theorem missing_display_prefix_cannot_produce_a_replay {initial : DisplayBook} {capture : ReceivedSlice}
    {result : DisplayReplay} (missing : capture.received.prefix capture.firstSequence capture.stopBeforeSequence = none) :
    ¬ ReceivedDisplay initial capture result := by
  intro replayed
  obtain ⟨_, messages, typed, _⟩ := replayed
  have absent := receiver_gap_denies_typed_observation (decode := decodeOrderMessage) missing
  rw [typed] at absent
  cases absent

end MarketMath.US.MarketData.ITCH
