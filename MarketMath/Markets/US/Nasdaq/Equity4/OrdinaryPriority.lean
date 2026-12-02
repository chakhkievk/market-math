import MarketMath.Markets.US.Nasdaq.Equity4.BookProcessing
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Set.Basic

/-! Comparative rank for Rule 4757(a)(1)(A)–(C) and Rule 4756(c)(3)(C).
The effective book price, visibility and venue time priority belong to an interest
portion in the ordinary pass. A single order may expose multiple portions. -/

namespace MarketMath.Nasdaq.Equity4.Rule4757

universe t c

inductive Visibility
  | displayed
  | nonDisplayed

structure RankKey (VenueTime : Type t) where
  price : Rat
  visibility : Visibility
  time : VenueTime

def betterPrice (side : Side) (candidate other : Rat) : Prop :=
  match side with
  | .buy => other < candidate
  | .sell => candidate < other

/-- Strict pairwise precedence. Equal venue time and an unestablished price,
visibility or time key do not create an undocumented tie-breaking rule. -/
def ordinaryPrecedes {VenueTime : Type t} [LT VenueTime]
    (side : Side) (candidate other : RankKey VenueTime) : Prop :=
  betterPrice side candidate.price other.price ∨
    (candidate.price = other.price ∧
      ((candidate.visibility = .displayed ∧ other.visibility = .nonDisplayed) ∨
        (candidate.visibility = other.visibility ∧ candidate.time < other.time)))

theorem ordinary_priority_irrefl {VenueTime : Type t} [Preorder VenueTime]
    (side : Side) (key : RankKey VenueTime) : ¬ ordinaryPrecedes side key key := by
  intro rank
  rcases rank with better | ⟨_, lowerPriority⟩
  · cases side <;> exact lt_irrefl _ better
  · rcases lowerPriority with ⟨visible, hidden⟩ | ⟨_, earlier⟩
    · have conflict := visible.symm.trans hidden
      cases conflict
    · exact lt_irrefl _ earlier

theorem displayed_precedes_non_displayed_at_equal_price {VenueTime : Type t}
    [LT VenueTime] (side : Side) {displayed hidden : RankKey VenueTime}
    (equal : displayed.price = hidden.price)
    (visible : displayed.visibility = .displayed) (invisible : hidden.visibility = .nonDisplayed) :
    ordinaryPrecedes side displayed hidden :=
  Or.inr ⟨equal, Or.inl ⟨visible, invisible⟩⟩

/-- The candidate set is the eligible interest portions from the same
instrument, contra side and processing phase. It may be infinite. -/
structure OrdinarySelection (Interest : Type c) (VenueTime : Type t) where
  side : Side
  key : Interest → RankKey VenueTime
  eligible : Set Interest
  selected : Interest

def OrdinarySelection.valid {Interest : Type c} {VenueTime : Type t} [LT VenueTime]
    (selection : OrdinarySelection Interest VenueTime) : Prop :=
  selection.selected ∈ selection.eligible ∧
    ∀ ⦃candidate⦄, candidate ∈ selection.eligible →
      ¬ ordinaryPrecedes selection.side (selection.key candidate)
        (selection.key selection.selected)

theorem ordinary_selection_cannot_skip_higher_rank {Interest : Type c}
    {VenueTime : Type t} [LT VenueTime] {selection : OrdinarySelection Interest VenueTime}
    {candidate : Interest} (available : candidate ∈ selection.eligible)
    (earlier : ordinaryPrecedes selection.side (selection.key candidate)
      (selection.key selection.selected)) :
    ¬ selection.valid :=
  fun valid => valid.2 available earlier

end MarketMath.Nasdaq.Equity4.Rule4757
