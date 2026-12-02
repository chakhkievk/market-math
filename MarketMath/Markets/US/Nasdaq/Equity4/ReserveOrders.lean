import MarketMath.Markets.US.Nasdaq.Equity4.OrderUnits

/-! Equity 4 Rule 4703(h) under the revision operative November 21, 2026.
A parent order can have several displayed portions alive at the same time.
The branch for undersized hidden reserve at an actual refresh request needs
additional operational evidence. A small hidden balance alone is not a request. -/

namespace MarketMath.Nasdaq.Equity4.Reserve

open US.RegNMS Rule4757

inductive EntryProtocol | ouch | rash | fix
  deriving DecidableEq

inductive EntryTreatment | reject | displayEntire | hideEntire | splitReserve
  deriving DecidableEq

/-- This classifier acts only on the Reserve Size attribute of an in-scope
order. A different order rule may independently reject the same submission. -/
def entryTreatment (lot : RoundLot) (protocol : EntryProtocol) (displayedOrder : Bool)
    (requestedDisplay : Nat) : EntryTreatment :=
  if !displayedOrder then .hideEntire
  else if requestedDisplay < lot.shares then
    match protocol with
    | .ouch => .reject
    | .rash | .fix => .displayEntire
  else .splitReserve

/-- Nasdaq Equity Trader Alert 2025-12. This is the reserve-specific
restriction on an INET FIX replace. The absence of this rejection does
not settle other replacement checks. -/
def inetFixReplaceAddsProhibitedReserve (restingIsNonDisplayedWithoutReserve : Prop)
    (replacementMaxFloor : Option Nat) : Prop :=
  restingIsNonDisplayedWithoutReserve ∧ 0 < replacementMaxFloor.getD 0

theorem inet_fix_cannot_add_positive_floor_to_hidden_nonreserve_order {maxFloor : Nat}
    (positive : 0 < maxFloor) :
    inetFixReplaceAddsProhibitedReserve True (some maxFloor) :=
  ⟨trivial, positive⟩

inductive DisplayInstruction
  | fixed
  | random (range : Nat)
  deriving DecidableEq

/-- Use the operative lot and the rounded nominal size. The inequality is
written without truncating the upper endpoint when the range is small. -/
def DisplayInstruction.permits (instruction : DisplayInstruction) (lot : RoundLot)
    (requestedDisplay chosen : Nat) : Prop :=
  let nominal := displayedWholeLots lot requestedDisplay
  match instruction with
  | .fixed => 0 < nominal ∧ chosen = nominal
  | .random radius =>
      radius < nominal ∧ lot.shares ≤ chosen ∧ chosen % lot.shares = 0 ∧
      nominal - radius ≤ chosen ∧ chosen + lot.shares ≤ (nominal - radius) + 2 * radius

structure EntryRequest where
  lot : RoundLot
  protocol : EntryProtocol
  displayedOrder : Bool
  total : Nat
  requestedDisplay : Nat
  instruction : DisplayInstruction

structure Split where
  displayed : Nat
  hidden : Nat
  deriving DecidableEq

def remainingSplit (treatment : EntryTreatment) (remaining chosenDisplay : Nat) : Split :=
  match treatment with
  | .reject => ⟨0, 0⟩
  | .displayEntire => ⟨remaining, 0⟩
  | .hideEntire => ⟨0, remaining⟩
  | .splitReserve => ⟨min chosenDisplay remaining, remaining - min chosenDisplay remaining⟩

/-- The first presentation exposes the full parent size. This local contract
starts with a certified disposition following initial execution and routing.
Only the selected postable residual is partitioned here. -/
def EntryRequest.posts (request : EntryRequest) (presented executed removed remaining chosenDisplay : Nat)
    (posting : Split) : Prop :=
  let treatment := entryTreatment request.lot request.protocol request.displayedOrder request.requestedDisplay
  treatment ≠ .reject ∧ presented = request.total ∧
    Debits request.total (executed + removed) remaining ∧
    (treatment = .splitReserve → request.instruction.permits request.lot request.requestedDisplay chosenDisplay) ∧
    posting = remainingSplit treatment remaining chosenDisplay

theorem entry_split_preserves_unexecuted_quantity {treatment : EntryTreatment} {remaining chosen : Nat}
    (accepted : treatment ≠ .reject) :
    let result := remainingSplit treatment remaining chosen
    result.displayed + result.hidden = remaining := by
  cases treatment with
  | reject => exact (accepted rfl).elim
  | displayEntire => simp [remainingSplit]
  | hideEntire => simp [remainingSplit]
  | splitReserve =>
      change min chosen remaining + (remaining - min chosen remaining) = remaining
      omega

theorem initial_posting_has_the_certified_parent_residual {request : EntryRequest}
    {presented executed removed remaining chosen : Nat} {posting : Split}
    (posts : request.posts presented executed removed remaining chosen posting) :
    presented = request.total ∧ Debits request.total (executed + removed) (posting.displayed + posting.hidden) := by
  obtain ⟨accepted, full, residual, _, rfl⟩ := posts
  exact ⟨full, (entry_split_preserves_unexecuted_quantity accepted).symm ▸ residual⟩

structure HiddenPortion where
  shares : Nat
  price : Rat
  rankStamp : Nat
  deriving DecidableEq

structure DisplayedPortion where
  reference : Nat
  shares : Nat
  displayPrice : Rat
  rankPrice : Rat
  rankStamp : Nat
  deriving DecidableEq

def HiddenPortion.key (portion : HiddenPortion) : RankKey Nat :=
  ⟨portion.price, .nonDisplayed, portion.rankStamp⟩

def DisplayedPortion.key (portion : DisplayedPortion) : RankKey Nat :=
  ⟨portion.rankPrice, .displayed, portion.rankStamp⟩

structure Pieces where
  hidden : HiddenPortion
  displayed : List DisplayedPortion
  deriving DecidableEq

def Pieces.shownShares (pieces : Pieces) : Nat := (pieces.displayed.map (·.shares)).sum
def Pieces.total (pieces : Pieces) : Nat := pieces.shownShares + pieces.hidden.shares

def Pieces.openedWith (pieces : Pieces) (posting : Split) : Prop :=
  pieces.hidden.shares = posting.hidden ∧
    if posting.displayed = 0 then pieces.displayed = []
    else ∃ shown, pieces.displayed = [shown] ∧ shown.shares = posting.displayed

theorem posted_pieces_have_the_entry_split_total {pieces : Pieces} {posting : Split}
    (opens : pieces.openedWith posting) : pieces.total = posting.displayed + posting.hidden := by
  obtain ⟨hidden, shown⟩ := opens
  by_cases zero : posting.displayed = 0
  · simp [zero] at shown
    simp [Pieces.total, Pieces.shownShares, hidden, shown, zero]
  · simp [zero] at shown
    obtain ⟨portion, existsPart, shares⟩ := shown
    simp [Pieces.total, Pieces.shownShares, hidden, existsPart, shares]

structure State where
  pieces : Pieces
  pendingRefresh : Set Nat
  observedExecutions : Set Nat

def State.opened (pieces : Pieces) : State := ⟨pieces, ∅, ∅⟩

structure Terms where
  lot : RoundLot
  side : Side
  requestedDisplay : Nat
  instruction : DisplayInstruction

def crossesBelowLot (lot : RoundLot) (before after : Nat) : Prop :=
  lot.shares ≤ before ∧ after < lot.shares

inductive FilledPortion | hidden | displayed (reference : Nat)
  deriving DecidableEq

def State.executes (old new : State) (lot : RoundLot) (event shares : Nat) :
    FilledPortion → Prop
  | .hidden =>
      event ∉ old.observedExecutions ∧ 0 < shares ∧ shares ≤ old.pieces.hidden.shares ∧
      new = ⟨{ old.pieces with hidden := { old.pieces.hidden with shares := old.pieces.hidden.shares - shares } },
        old.pendingRefresh, insert event old.observedExecutions⟩
  | .displayed reference =>
      event ∉ old.observedExecutions ∧ 0 < shares ∧
      ∃ earlier portion later,
        old.pieces.displayed = earlier ++ portion :: later ∧ portion.reference = reference ∧
        shares ≤ portion.shares ∧
        new.pieces = { old.pieces with displayed :=
          earlier ++ { portion with shares := portion.shares - shares } :: later } ∧
        new.observedExecutions = insert event old.observedExecutions ∧
        (crossesBelowLot lot portion.shares (portion.shares - shares) →
          new.pendingRefresh = insert event old.pendingRefresh) ∧
        (¬ crossesBelowLot lot portion.shares (portion.shares - shares) →
          new.pendingRefresh = old.pendingRefresh)

theorem portion_execution_debits_parent {old new : State} {lot : RoundLot} {event shares : Nat}
    {portion : FilledPortion} (executes : old.executes new lot event shares portion) :
    Debits old.pieces.total shares new.pieces.total := by
  cases portion with
  | hidden =>
      obtain ⟨_, _, available, rfl⟩ := executes
      change old.pieces.shownShares + (old.pieces.hidden.shares - shares) + shares =
        old.pieces.shownShares + old.pieces.hidden.shares
      omega
  | displayed reference =>
      obtain ⟨_, _, earlier, before, later, view, _, available, after, _⟩ := executes
      unfold Debits Pieces.total Pieces.shownShares
      rw [after]
      simp [view, List.map_append, List.sum_append]
      omega

theorem hidden_debit_preserves_display_and_requests {old new : State} {lot : RoundLot}
    {event shares : Nat} (executes : old.executes new lot event shares .hidden) :
    new.pieces.displayed = old.pieces.displayed ∧ new.pendingRefresh = old.pendingRefresh ∧
      new.pieces.hidden.price = old.pieces.hidden.price ∧ new.pieces.hidden.rankStamp = old.pieces.hidden.rankStamp := by
  obtain ⟨_, _, _, rfl⟩ := executes
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem exact_round_lot_is_above_refresh_boundary (lot : RoundLot) (prior : Nat) :
    ¬ crossesBelowLot lot prior lot.shares :=
  fun cross => (Nat.lt_irrefl _ cross.2)

inductive PostingContext
  | ordinary (priceAllowedByOrderType : Rat → Rat → Prop)
  | racedWithHidden (lockingPrice : Rat)
  | racedWithDisplay (lockingPrice increment : Rat)

structure Placement where
  shown : Nat
  displayPrice : Rat
  rankPrice : Rat
  takesLiquidity : Bool
  autoRoutes : Bool
  deriving DecidableEq

def priceAwayFromLock (side : Side) (lockingPrice increment : Rat) : Rat :=
  match side with
  | .buy => lockingPrice - increment
  | .sell => lockingPrice + increment

/-- The case and the operative tick are evidence at the actual posting
event. A Trade Now action by the resting order is a separate event. -/
def PostingContext.priceClears (context : PostingContext) (side : Side) (placement : Placement) : Prop :=
  match context with
  | .ordinary allows => allows placement.displayPrice placement.rankPrice
  | .racedWithHidden price => placement.displayPrice = price ∧ placement.rankPrice = price
  | .racedWithDisplay price increment =>
      0 < increment ∧ placement.displayPrice = priceAwayFromLock side price increment ∧
        placement.rankPrice = placement.displayPrice

def PostingContext.clears (context : PostingContext) (side : Side) (placement : Placement) : Prop :=
  placement.autoRoutes = false ∧ placement.takesLiquidity = false ∧ context.priceClears side placement

/-- This check is for posting after the full-size initial attempt. It also
covers the approval order's case where the first display would lock. -/
def initialPlacementClears (pieces : Pieces) (side : Side) (context : PostingContext) : Prop :=
  ∀ piece ∈ pieces.displayed, context.priceClears side ⟨piece.shares, piece.displayPrice, piece.rankPrice, false, false⟩

structure Refresh where
  causedBy : Nat
  chosen : Nat
  placed : Placement
  reference : Nat
  stamp : Nat

def Refresh.portion (refresh : Refresh) : DisplayedPortion :=
  ⟨refresh.reference, refresh.placed.shown, refresh.placed.displayPrice, refresh.placed.rankPrice, refresh.stamp⟩

def State.refreshes (old new : State) (terms : Terms) (context : PostingContext) (refresh : Refresh) : Prop :=
  refresh.causedBy ∈ old.pendingRefresh ∧ refresh.causedBy ∈ old.observedExecutions ∧
  terms.instruction.permits terms.lot terms.requestedDisplay refresh.chosen ∧
  0 < refresh.chosen ∧ refresh.chosen ≤ old.pieces.hidden.shares ∧ refresh.placed.shown = refresh.chosen ∧
  context.clears terms.side refresh.placed ∧
  (∀ oldPortion ∈ old.pieces.displayed, oldPortion.reference ≠ refresh.reference ∧ oldPortion.rankStamp < refresh.stamp) ∧
  old.pieces.hidden.rankStamp < refresh.stamp ∧
  new = ⟨⟨{ old.pieces.hidden with shares := old.pieces.hidden.shares - refresh.chosen },
    old.pieces.displayed ++ [refresh.portion]⟩,
    old.pendingRefresh \ {refresh.causedBy}, old.observedExecutions⟩

theorem refresh_transfers_shares_preserves_rank_and_consumes_request {old new : State} {terms : Terms}
    {context : PostingContext} {refresh : Refresh} (step : old.refreshes new terms context refresh) :
    new.pieces.total = old.pieces.total ∧ new.pieces.displayed = old.pieces.displayed ++ [refresh.portion] ∧
    new.pieces.hidden.price = old.pieces.hidden.price ∧ new.pieces.hidden.rankStamp = old.pieces.hidden.rankStamp ∧
    refresh.causedBy ∉ new.pendingRefresh := by
  obtain ⟨_, _, _, _, available, size, _, _, _, rfl⟩ := step
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · simp [Pieces.total, Pieces.shownShares, Refresh.portion, List.map_append, List.sum_append, size]
    omega
  · intro reuse
    exact reuse.2 rfl

theorem refresh_cannot_automatically_route {old new : State} {terms : Terms}
    {context : PostingContext} {refresh : Refresh} (step : old.refreshes new terms context refresh) :
    refresh.placed.autoRoutes = false :=
  step.2.2.2.2.2.2.1.1

theorem replenishment_is_liquidity_provision {old new : State} {terms : Terms}
    {context : PostingContext} {refresh : Refresh} (step : old.refreshes new terms context refresh) :
    refresh.placed.takesLiquidity = false :=
  step.2.2.2.2.2.2.1.2.1

theorem same_request_cannot_refresh_twice_in_successive_steps {old next later : State} {terms : Terms}
    {context anotherContext : PostingContext} {first second : Refresh}
    (step : old.refreshes next terms context first) (sameRequest : second.causedBy = first.causedBy) :
    ¬ next.refreshes later terms anotherContext second := by
  intro repeats
  have spent := (refresh_transfers_shares_preserves_rank_and_consumes_request step).2.2.2.2
  exact spent (sameRequest ▸ repeats.1)

theorem older_display_precedes_its_replenishment_at_equal_rank_price {old next : State} {terms : Terms}
    {context : PostingContext} {refresh : Refresh} {previous : DisplayedPortion}
    (step : old.refreshes next terms context refresh) (present : previous ∈ old.pieces.displayed)
    (samePrice : previous.rankPrice = refresh.portion.rankPrice) :
    ordinaryPrecedes terms.side previous.key refresh.portion.key := by
  obtain ⟨_, _, _, _, _, _, _, stamps, _, _⟩ := step
  exact Or.inr ⟨samePrice, Or.inr ⟨rfl, (stamps previous present).2⟩⟩

theorem hidden_portion_outprices_reentered_display (side : Side) (hidden : HiddenPortion)
    (refreshed : DisplayedPortion) (better : betterPrice side hidden.price refreshed.rankPrice) :
    ordinaryPrecedes side hidden.key refreshed.key :=
  Or.inl better

end MarketMath.Nasdaq.Equity4.Reserve
