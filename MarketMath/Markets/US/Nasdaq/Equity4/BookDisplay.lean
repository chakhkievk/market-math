import MarketMath.Markets.US.Nasdaq.Equity4.OrdinaryPriority

/-! Rule 4756(c)(2), best priced order display to the network processor. -/

namespace MarketMath.Nasdaq.Equity4

open Rule4757
universe q

/-- One security and side. The adapter supplies the exact aggregate of displayed
interest at this price or better, including odd lots and excluding hidden interest. -/
structure DisplayAggregate (Quantity : Type q) where
  quotingSide : Side
  normalUnit : Quantity
  displayedAtOrBetter : Rat → Quantity

structure ReportedQuote (Quantity : Type q) where
  price : Rat
  shares : Quantity

variable {Quantity : Type q} [AddMonoid Quantity] [LinearOrder Quantity]

def roundedDownToLot (lot aggregate reported : Quantity) : Prop :=
  (∃ lots : Nat, reported = lots • lot) ∧ reported ≤ aggregate ∧
    ∀ lots : Nat, lots • lot ≤ aggregate → lots • lot ≤ reported

def DisplayAggregate.reports (book : DisplayAggregate Quantity)
    (reported : ReportedQuote Quantity) : Prop :=
  0 < book.normalUnit ∧ book.normalUnit ≤ book.displayedAtOrBetter reported.price ∧
    (∀ ⦃price⦄, book.normalUnit ≤ book.displayedAtOrBetter price →
      ¬ betterPrice book.quotingSide price reported.price) ∧
    roundedDownToLot book.normalUnit (book.displayedAtOrBetter reported.price) reported.shares

theorem display_rounded_size_unique {lot aggregate left right : Quantity}
    (l : roundedDownToLot lot aggregate left) (r : roundedDownToLot lot aggregate right) :
    left = right := by
  obtain ⟨⟨lotsLeft, leftSize⟩, leftBound, leftMax⟩ := l
  obtain ⟨⟨lotsRight, rightSize⟩, rightBound, rightMax⟩ := r
  subst left
  subst right
  exact le_antisymm (rightMax lotsLeft leftBound) (leftMax lotsRight rightBound)

theorem displayed_quote_price_unique {book : DisplayAggregate Quantity}
    {left right : ReportedQuote Quantity} (l : book.reports left) (r : book.reports right) :
    left.price = right.price := by
  have noBetterLeft := l.2.2.1 r.2.1
  have noBetterRight := r.2.2.1 l.2.1
  generalize book.quotingSide = side at noBetterLeft noBetterRight
  cases side with
  | buy => exact le_antisymm (le_of_not_gt noBetterRight) (le_of_not_gt noBetterLeft)
  | sell => exact le_antisymm (le_of_not_gt noBetterLeft) (le_of_not_gt noBetterRight)

end MarketMath.Nasdaq.Equity4
