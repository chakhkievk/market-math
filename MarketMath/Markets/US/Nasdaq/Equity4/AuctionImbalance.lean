import MarketMath.Markets.US.Nasdaq.Equity4.AuctionPricing

/-! The second price criterion is evaluated over a complete, duplicate-free
list of positively sized interest of the specified cross classes. -/

namespace MarketMath.Nasdaq.Equity4.Auction

def Cross.interestCountedForTie (cross : Cross) (interest : Interest) : Prop :=
  interest.eligibleForCross ∧
    match cross with
    | .opening => interest.classification.openingProtected
    | .closing => interest.classification.closingProtected
    | .halt => True
    | .luldClosing | .hybridClosing =>
        interest.classification.closingProtected ∨ interest.classification = .other

variable {Order : Type*} [DecidableEq Order]

def MatchingView.countedOrdersAreComplete (view : MatchingView Order) (cross : Cross)
    (orders : List Order) : Prop :=
  orders.Nodup ∧ ∀ order, order ∈ orders ↔
    0 < view.available order ∧ cross.interestCountedForTie (view.interest order)

def MatchingView.unmatchedFor (view : MatchingView Order) (orders : List Order)
    (fills : List (Fill Order)) : Nat :=
  orders.foldr (fun order total =>
    (view.available order - sharesAllocatedTo order fills) + total) 0

/-- At a price, count only the named unpaired shares among the allocations
attaining maximum execution. No aggregate imbalance rule is imposed across
incompatible order pairs. -/
def MatchingView.hasUnmatchedCount (view : MatchingView Order) (cross : Cross)
    (orders : List Order) (price : Rat) (unmatched : Nat) : Prop :=
  ∃ best, view.maximizesAt cross price best ∧ unmatched = view.unmatchedFor orders best ∧
    ∀ alternative, view.maximizesAt cross price alternative →
      unmatched ≤ view.unmatchedFor orders alternative

theorem unmatched_count_unique_at_price {view : MatchingView Order} {cross : Cross}
    {orders : List Order} {price : Rat} {left right : Nat}
    (l : view.hasUnmatchedCount cross orders price left)
    (r : view.hasUnmatchedCount cross orders price right) : left = right := by
  obtain ⟨leftFills, leftBest, leftScore, leftBound⟩ := l
  obtain ⟨rightFills, rightBest, rightScore, rightBound⟩ := r
  exact le_antisymm (rightScore ▸ leftBound rightFills rightBest)
    (leftScore ▸ rightBound leftFills leftBest)

def PriceView.agreesWithUnmatched (prices : PriceView) (view : MatchingView Order) (cross : Cross)
    (orders : List Order) : Prop :=
  view.countedOrdersAreComplete cross orders ∧
    ∀ price ∈ prices.considered,
      view.hasUnmatchedCount cross orders price (prices.unmatchedCriterion price)

theorem selected_unmatched_no_higher_than_any_equal_volume_plan {prices : PriceView}
    {view : MatchingView Order} {cross : Cross} {orders : List Order} {selected other : Rat}
    {fills : List (Fill Order)} (data : prices.agreesWithUnmatched view cross orders)
    (selects : prices.standardSelects selected) (candidate : other ∈ prices.mostExecutable)
    (volume : view.maximizesAt cross other fills) :
    prices.unmatchedCriterion selected ≤ view.unmatchedFor orders fills := by
  obtain ⟨_, _, _, least⟩ := data.2 other candidate.1
  exact le_trans (unmatched_criterion_cannot_choose_lower_volume selects candidate) (least fills volume)

end MarketMath.Nasdaq.Equity4.Auction
