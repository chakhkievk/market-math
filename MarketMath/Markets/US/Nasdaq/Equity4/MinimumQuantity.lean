import MarketMath.Markets.US.Nasdaq.Equity4.OrderUnits
import MarketMath.Markets.US.Nasdaq.Equity4.Routing

/-! Equity 4 Rule 4703(e), revision operative November 21, 2026.
An observed priority queue is a projection of one documented continuous
entry attempt. The queue retains smaller orders which fail the incoming
minimum so that they can stop the attempt in its second mode. -/

namespace MarketMath.Nasdaq.Equity4.MinimumQuantity

open Rule4757 US.RegNMS

inductive Protocol | ouch | flite | rash | fix
  deriving DecidableEq

inductive Mode | aggregate | perOrder
  deriving DecidableEq

/-- The value is supplied by the effective Nasdaq MAQ configuration for the
identified order entry, independent of the order's minimum share field. -/
def modeForMaqSetting (perContraConfigured : Bool) : Mode :=
  if perContraConfigured then .perOrder else .aggregate

abbrev TimeInForce := Rule4758.MIDPTimeInForce

def permittedMinimum (lot : RoundLot) (protocol : Protocol) (requested : Nat) : Option Nat :=
  if requested < lot.shares then none else
    match protocol with
    | .ouch | .flite => some requested
    | .rash | .fix => some (displayedWholeLots lot requested)

structure EntryRequest where
  lot : RoundLot
  protocol : Protocol
  mode : Mode
  side : Side
  quantity : Nat
  requestedMinimum : Nat
  displayMarked : Bool
  requestedTimeInForce : TimeInForce
  routing : Option Rule4758.Strategy

def EntryRequest.effectiveTimeInForce (request : EntryRequest) : TimeInForce :=
  if request.displayMarked then .immediateOrCancel else request.requestedTimeInForce

/-- The MIDP exception has its own entry and return boundaries. Any other
claimed routing exception must come from the applicable strategy rule. -/
def EntryRequest.admits (request : EntryRequest) (minimum : Nat) (otherRoutingException : Prop) : Prop :=
  request.lot.shares ≤ request.quantity ∧
    permittedMinimum request.lot request.protocol request.requestedMinimum = some minimum ∧
    match request.routing with
    | .none => True
    | some .midp =>
        request.requestedMinimum ≤ request.quantity ∧
        (request.effectiveTimeInForce = .marketHoursDay ∨ request.effectiveTimeInForce = .immediateOrCancel)
    | some _ => otherRoutingException

theorem display_mark_forces_ioc {request : EntryRequest} (marked : request.displayMarked = true) :
    request.effectiveTimeInForce = .immediateOrCancel := by
  simp [EntryRequest.effectiveTimeInForce, marked]

theorem admitted_midp_meets_original_quantity_minimum {request : EntryRequest}
    {minimum : Nat} {exception : Prop} (admitted : request.admits minimum exception)
    (route : request.routing = some .midp) : request.requestedMinimum ≤ request.quantity := by
  have routing := admitted.2.2
  rw [route] at routing
  exact routing.1

def residualMinimum (originalMinimum sharesRemaining : Nat) : Nat := min originalMinimum sharesRemaining

theorem partial_residual_below_minimum_reduces_the_threshold {original remaining : Nat}
    (below : remaining < original) : residualMinimum original remaining = remaining :=
  min_eq_right (Nat.le_of_lt below)

structure Contra (Order : Type*) where
  order : Order
  rank : RankKey Nat
  executable : Nat
  tradePrice : Rat

structure Allocation (Order : Type*) where
  resting : Order
  shares : Nat
  price : Rat
  deriving DecidableEq

def filledShares {Order : Type*} (fills : List (Allocation Order)) : Nat := (fills.map (·.shares)).sum

def capacity {Order : Type*} (queue : List (Contra Order)) : Nat := (queue.map (·.executable)).sum

def PriorityQueue {Order : Type*} (contraSide : Side) (queue : List (Contra Order)) : Prop :=
  (queue.map (·.order)).Nodup ∧ (∀ item ∈ queue, 0 < item.executable) ∧
    queue.Pairwise (fun earlier later => ¬ ordinaryPrecedes contraSide later.rank earlier.rank)

theorem queue_head_respects_ordinary_priority {Order : Type*} {side : Side}
    {head later : Contra Order} {tail : List (Contra Order)}
    (ordered : PriorityQueue side (head :: tail)) (member : later ∈ tail) :
    ¬ ordinaryPrecedes side later.rank head.rank :=
  (List.pairwise_cons.mp ordered.2.2).1 later member

def contraSide : Side → Side
  | .buy => .sell
  | .sell => .buy

structure Scan (Order : Type*) where
  fills : List (Allocation Order)
  remaining : Nat
  blockedBy : Option Order
  deriving DecidableEq

/-- Execute against the supplied queue until exhaustion or the first
below-minimum individual execution. Available size already incorporates
other constraints from the underlying book. -/
def scan {Order : Type*} (mode : Mode) (minimum : Nat) :
    List (Contra Order) → Nat → Scan Order
  | [], remaining => ⟨[], remaining, none⟩
  | next :: later, remaining =>
      if remaining = 0 then ⟨[], 0, none⟩ else
        let amount := min remaining next.executable
        if mode = .perOrder ∧ amount < residualMinimum minimum remaining then
          ⟨[], remaining, some next.order⟩
        else
          let result := scan mode minimum later (remaining - amount)
          { result with fills := ⟨next.order, amount, next.tradePrice⟩ :: result.fills }

theorem scan_conserves_initial_quantity {Order : Type*} (mode : Mode) (minimum : Nat)
    (queue : List (Contra Order)) (quantity : Nat) :
    filledShares (scan mode minimum queue quantity).fills + (scan mode minimum queue quantity).remaining =
      quantity := by
  induction queue generalizing quantity with
  | nil => simp [scan, filledShares]
  | cons next later previous =>
      by_cases zero : quantity = 0
      · simp [scan, zero, filledShares]
      · by_cases blocked : mode = .perOrder ∧
            min quantity next.executable < residualMinimum minimum quantity
        · simp [scan, zero, blocked, filledShares]
        · have balance := previous (quantity - min quantity next.executable)
          simp only [scan, zero, blocked, ite_false, filledShares, List.map_cons, List.sum_cons]
          simp only [filledShares] at balance
          omega

theorem first_small_contra_stops_scan_without_skipping {Order : Type*}
    {head : Contra Order} {tail : List (Contra Order)} {minimum quantity : Nat}
    (positive : 0 < quantity) (small : min quantity head.executable < residualMinimum minimum quantity) :
    scan .perOrder minimum (head :: tail) quantity = ⟨[], quantity, some head.order⟩ := by
  simp [scan, Nat.ne_of_gt positive, small]

theorem aggregate_scan_takes_available_capacity_up_to_order_size {Order : Type*}
    (minimum quantity : Nat) (queue : List (Contra Order)) :
    filledShares (scan .aggregate minimum queue quantity).fills = min quantity (capacity queue) := by
  induction queue generalizing quantity with
  | nil => simp [scan, capacity, filledShares]
  | cons head tail ih =>
      by_cases zero : quantity = 0
      · simp [scan, zero, filledShares]
      · simp [scan, zero, capacity, filledShares] at *
        have later := ih (quantity - min quantity head.executable)
        omega

structure LockingInterest where
  price : Rat
  shares : Nat
  deriving DecidableEq

def locksAt (side : Side) (orderPrice contraPrice : Rat) : Prop :=
  match side with
  | .buy => contraPrice ≤ orderPrice
  | .sell => orderPrice ≤ contraPrice

structure RepriceEvidence where
  incomingLimit : Rat
  lockingInterest : List LockingInterest
  bestLock : LockingInterest
  increment : Rat
  tickBasis : Rat

def RepriceEvidence.valid (evidence : RepriceEvidence) (side : Side)
    (threshold : Nat) (schedule : TickSchedule) : Prop :=
  evidence.bestLock ∈ evidence.lockingInterest ∧
    (∀ item ∈ evidence.lockingInterest,
      locksAt side evidence.incomingLimit item.price ∧ item.shares < threshold ∧
        ¬ betterPrice (contraSide side) item.price evidence.bestLock.price) ∧
    evidence.increment = schedule.increment evidence.tickBasis

def nextPassivePrice (side : Side) (reference increment : Rat) : Rat :=
  match side with
  | .buy => reference - increment
  | .sell => reference + increment

inductive Disposition
  | completed
  | cancel
  | postHidden
  | repriceHidden (price : Rat)
  | needsDisposition
  deriving DecidableEq

structure Attempt (Order : Type*) where
  scan : Scan Order
  disposition : Disposition
  deriving DecidableEq

def ordinaryDisposition (timeInForce : TimeInForce) (remaining : Nat) : Disposition :=
  if remaining = 0 then .completed
  else if timeInForce = .immediateOrCancel then .cancel else .postHidden

/-- The current source unambiguously reprices in the all-small locking
case. A first blocker with a sufficient order deeper in the queue has
no execution in this projection and needs exact operational evidence
for the final disposition when it is not IOC. -/
def plan {Order : Type*} (mode : Mode) (side : Side) (timeInForce : TimeInForce)
    (minimum quantity : Nat) (queue : List (Contra Order)) (reprice : Option RepriceEvidence) :
    Attempt Order :=
  if quantity < minimum then
    ⟨⟨[], quantity, none⟩, .needsDisposition⟩
  else if mode = .aggregate ∧ min quantity (capacity queue) < minimum then
    ⟨⟨[], quantity, none⟩, ordinaryDisposition timeInForce quantity⟩
  else
    let result := scan mode minimum queue quantity
    let disposition :=
      if result.remaining = 0 then .completed
      else if timeInForce = .immediateOrCancel then .cancel
      else if mode = .perOrder then
        if result.blockedBy.isSome && !result.fills.isEmpty then .cancel
        else if result.fills.isEmpty then
          match reprice with
          | some lock => .repriceHidden (nextPassivePrice side lock.bestLock.price lock.increment)
          | none => if result.blockedBy.isSome then .needsDisposition else .postHidden
        else .postHidden
      else .postHidden
    ⟨result, disposition⟩

theorem insufficient_aggregate_emits_no_fills {Order : Type*} {minimum quantity : Nat}
    {queue : List (Contra Order)} (side : Side) (timeInForce : TimeInForce)
    (shortfall : min quantity (capacity queue) < minimum) :
    (plan .aggregate side timeInForce minimum quantity queue none).scan.fills = [] := by
  by_cases tooSmall : quantity < minimum <;> simp [plan, tooSmall, shortfall]

theorem plan_conserves_initial_quantity {Order : Type*} (mode : Mode) (side : Side)
    (timeInForce : TimeInForce) (minimum quantity : Nat) (queue : List (Contra Order))
    (reprice : Option RepriceEvidence) :
    let attempt := plan mode side timeInForce minimum quantity queue reprice
    filledShares attempt.scan.fills + attempt.scan.remaining = quantity := by
  unfold plan
  split
  · simp [filledShares]
  · split
    · simp [filledShares]
    · exact scan_conserves_initial_quantity mode minimum queue quantity

theorem order_smaller_than_its_initial_minimum_has_no_entry_execution {Order : Type*}
    (mode : Mode) (side : Side) (tif : TimeInForce) (queue : List (Contra Order))
    (lock : Option RepriceEvidence) {minimum quantity : Nat} (tooSmall : quantity < minimum) :
    (plan mode side tif minimum quantity queue lock).scan.fills = [] := by
  simp [plan, tooSmall]

def restingCanExecute (effectiveMinimum incomingSize : Nat) : Prop :=
  effectiveMinimum ≤ incomingSize

theorem resting_minimum_checks_each_incoming_order {threshold incoming : Nat} (tooSmall : incoming < threshold) :
    ¬ restingCanExecute threshold incoming := Nat.not_le_of_lt tooSmall

end MarketMath.Nasdaq.Equity4.MinimumQuantity
