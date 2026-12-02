import MarketMath.Markets.US.Nasdaq.Equity4.PostTrade
import MarketMath.Markets.US.Nasdaq.OpeningCrossFees
import Mathlib.Algebra.Group.Nat.Defs

/-! One-security, single-price cross allocations. The candidate supplies the
event's eligible order state and applicable compatibility alongside the explicit
imbalance-order restrictions of Equity 4 Rule 4702. -/

namespace MarketMath.Nasdaq.Equity4.Auction

open Rule4757

inductive Cross | opening | closing | halt | luldClosing | hybridClosing
  deriving DecidableEq

inductive InterestClass
  | marketOnOpen | limitOnOpen | earlyMarketHours | openingImbalanceOnly
  | marketOnClose | limitOnClose | closingImbalanceOnly | other
  deriving DecidableEq

def InterestClass.openingProtected : InterestClass → Prop
  | .marketOnOpen | .limitOnOpen | .earlyMarketHours => True
  | _ => False

def InterestClass.closingProtected : InterestClass → Prop
  | .marketOnClose | .limitOnClose => True
  | _ => False

/-- Opening Imbalance Only and Closing Imbalance Only contra restrictions.
The halt's time-in-force and order eligibility are supplied for that event. -/
def Cross.pairClasses (cross : Cross) (buy sell : InterestClass) : Prop :=
  match cross with
  | .opening =>
      (buy = .openingImbalanceOnly → sell.openingProtected) ∧
      (sell = .openingImbalanceOnly → buy.openingProtected)
  | .closing | .luldClosing | .hybridClosing =>
      (buy = .closingImbalanceOnly → sell.closingProtected) ∧
      (sell = .closingImbalanceOnly → buy.closingProtected)
  | .halt => True

theorem closing_imbalance_only_needs_moc_or_loc {contra : InterestClass}
    (allows : Cross.closing.pairClasses .closingImbalanceOnly contra) :
    contra = .marketOnClose ∨ contra = .limitOnClose := by
  have qualifies := allows.1 rfl
  cases contra <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim qualifies

theorem two_opening_imbalance_only_orders_cannot_pair :
    ¬ Cross.opening.pairClasses .openingImbalanceOnly .openingImbalanceOnly :=
  fun allows => allows.1 rfl

structure Interest where
  side : Side
  classification : InterestClass
  eligibleForCross : Prop
  /-- Effective bound at the cross, after applicable order processing. -/
  effectiveLimit : Option Rat

def Interest.canExecuteAt (order : Interest) (price : Rat) : Prop :=
  match order.effectiveLimit with
  | none => True
  | some limit =>
    match order.side with
    | .buy => price ≤ limit
    | .sell => limit ≤ price

structure Fill (Order : Type*) where
  buyOrder : Order
  sellOrder : Order
  shares : Nat

variable {Order : Type*}

def Fill.valid (fill : Fill Order) (cross : Cross) (price : Rat) (interest : Order → Interest) : Prop :=
  let buyer := interest fill.buyOrder
  let seller := interest fill.sellOrder
  0 < fill.shares ∧ buyer.side = .buy ∧ seller.side = .sell ∧
    buyer.eligibleForCross ∧ seller.eligibleForCross ∧
    buyer.canExecuteAt price ∧ seller.canExecuteAt price ∧
    cross.pairClasses buyer.classification seller.classification

theorem valid_fill_has_distinct_orders {fill : Fill Order} {cross : Cross} {price : Rat}
    {interest : Order → Interest} (valid : fill.valid cross price interest) :
    fill.buyOrder ≠ fill.sellOrder := by
  intro same
  have buy := valid.2.1
  rw [same, valid.2.2.1] at buy
  cases buy

def pairedShares : List (Fill Order) → Nat
  | [] => 0
  | fill :: rest => fill.shares + pairedShares rest

variable [DecidableEq Order]

def Fill.sharesFor (fill : Fill Order) (order : Order) : Nat :=
  (if fill.buyOrder = order then fill.shares else 0) +
    (if fill.sellOrder = order then fill.shares else 0)

def sharesAllocatedTo (order : Order) : List (Fill Order) → Nat
  | [] => 0
  | fill :: rest => fill.sharesFor order + sharesAllocatedTo order rest

structure MatchingView (Order : Type*) where
  interest : Order → Interest
  available : Order → Nat
  /-- Any remaining venue compatibility, authorization and priority
  constraints for the candidate fills at this price. -/
  additionalAllocationRules : Rat → List (Fill Order) → Prop

def MatchingView.feasible (view : MatchingView Order) (cross : Cross) (price : Rat)
    (fills : List (Fill Order)) : Prop :=
  (∀ fill ∈ fills, fill.valid cross price view.interest) ∧
    (∀ order, sharesAllocatedTo order fills ≤ view.available order) ∧
    view.additionalAllocationRules price fills

def MatchingView.maximizesAt (view : MatchingView Order) (cross : Cross) (price : Rat)
    (fills : List (Fill Order)) : Prop :=
  view.feasible cross price fills ∧
    ∀ alternative, view.feasible cross price alternative →
      pairedShares alternative ≤ pairedShares fills

/-- The first priority stage at each candidate price has an attaining
allocation. This requirement makes the score an evidenced share count. -/
def MatchingView.hasVolume (view : MatchingView Order) (cross : Cross) (price : Rat)
    (volume : Nat) : Prop :=
  ∃ fills, view.maximizesAt cross price fills ∧ volume = pairedShares fills

theorem attainable_maximum_volume_unique {view : MatchingView Order} {cross : Cross} {price : Rat}
    {left right : Nat} (l : view.hasVolume cross price left) (r : view.hasVolume cross price right) :
    left = right := by
  obtain ⟨leftFills, leftBest, rfl⟩ := l
  obtain ⟨rightFills, rightBest, rfl⟩ := r
  exact le_antisymm (rightBest.2 _ leftBest.1) (leftBest.2 _ rightBest.1)

theorem fill_shares_le_allocated {order : Order} {fill : Fill Order} {fills : List (Fill Order)}
    (included : fill ∈ fills) (isLeg : fill.buyOrder = order ∨ fill.sellOrder = order) :
    fill.shares ≤ sharesAllocatedTo order fills := by
  induction fills with
  | nil => cases included
  | cons first rest ih =>
    change fill.shares ≤ first.sharesFor order + sharesAllocatedTo order rest
    rcases List.mem_cons.mp included with same | later
    · subst first
      rcases isLeg with buy | sell
      · simp [Fill.sharesFor, buy]
        omega
      · simp [Fill.sharesFor, sell]
        omega
    · have bounded := ih later
      omega

universe s v p d

variable {Security : Type s} {OrderId : Security → Type v} {security : Security}

/-- The execution debit is applied to both legs of every fill in this
allocation. Cancellations and residual processing use separate transitions. -/
def allocationDebitsBook (security : Security) [DecidableEq (OrderId security)]
    (before after : QuantityBook OrderId (fun _ => Nat)) (fills : List (Fill (OrderId security))) : Prop :=
  (∀ order, after security order + sharesAllocatedTo order fills = before security order) ∧
    unchangedOutside before after {key : Sigma OrderId | key.1 = security}

theorem included_fill_debits_both_book_legs [DecidableEq (OrderId security)]
    {before after : QuantityBook OrderId (fun _ => Nat)} {fills : List (Fill (OrderId security))}
    {fill : Fill (OrderId security)} (book : allocationDebitsBook (OrderId := OrderId) security before after fills)
    (included : fill ∈ fills) :
    after security fill.buyOrder + fill.shares ≤ before security fill.buyOrder ∧
      after security fill.sellOrder + fill.shares ≤ before security fill.sellOrder := by
  constructor
  · rw [← book.1 fill.buyOrder]
    exact Nat.add_le_add_left (fill_shares_le_allocated included (Or.inl rfl)) _
  · rw [← book.1 fill.sellOrder]
    exact Nat.add_le_add_left (fill_shares_le_allocated included (Or.inr rfl)) _

def ClearingHandoff {O : Type*} {Participant : Type p} {Day : Type d} (security : Security)
    (price : Rat) (fill : Fill O) (owners : O → Participant) (day : Day)
    (record : ClearingTrade (fun _ : Security => Nat) Participant Day) : Prop :=
  record.details = { security := security, quantity := fill.shares, price := price } ∧
    record.buyer = owners fill.buyOrder ∧ record.seller = owners fill.sellOrder ∧ record.tradeDate = day

theorem auction_trade_report_uses_cross_price {O : Type*} {Participant : Type p} {Day : Type d}
    {price : Rat} {fill : Fill O} {owners : O → Participant} {day : Day}
    {record : ClearingTrade (fun _ : Security => Nat) Participant Day}
    (handoff : ClearingHandoff security price fill owners day record) :
    record.participantReport.1.price = price :=
  congrArg TradeDetails.price handoff.1

def openingFeeMatches (cross : Cross) (price : Rat) (fill : Fill Order) (chargedOrder : Order)
    (feeClass : Order → Equity7.OpeningOrderFeeClass) (facts : Equity7.OpeningFeeFacts) : Prop :=
  cross = .opening ∧ 1 ≤ price ∧
    (chargedOrder = fill.buyOrder ∨ chargedOrder = fill.sellOrder) ∧
    facts.executedShares = fill.shares ∧ facts.feeClass = feeClass chargedOrder

end MarketMath.Nasdaq.Equity4.Auction
