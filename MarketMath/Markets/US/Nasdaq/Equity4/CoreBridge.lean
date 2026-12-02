import MarketMath.Core.Priority
import MarketMath.Markets.US.Nasdaq.Equity4.OrdinaryPriority

/-! # Nasdaq Rule 4757(a)(1) as an instance of the universal priority

The ordinary Nasdaq rank (price, then displayed before non-displayed, then venue time)
is shown to be a strict order that refines universal price priority. The universal
theorem `selection_at_best_price` then gives best-price execution for every valid
Nasdaq ordinary selection, with no further Nasdaq-specific argument.
-/

namespace MarketMath.Nasdaq.Equity4.Rule4757

universe t c

def Side.toCore : Side → Core.Side
  | .buy => .buy
  | .sell => .sell

theorem betterPrice_iff_core (side : Side) (candidate other : Rat) :
    betterPrice side candidate other ↔
      Core.Order.BetterPrice side.toCore (some candidate) (some other) := by
  cases side <;> rfl

theorem ordinary_priority_trans {VenueTime : Type t} [Preorder VenueTime] (side : Side)
    {x y z : RankKey VenueTime}
    (hxy : ordinaryPrecedes side x y) (hyz : ordinaryPrecedes side y z) :
    ordinaryPrecedes side x z := by
  have priceTrans : ∀ {a b c : Rat}, betterPrice side a b → betterPrice side b c →
      betterPrice side a c := by
    intro a b c hab hbc
    cases side
    · exact lt_trans hbc hab
    · exact lt_trans hab hbc
  rcases hxy with better₁ | ⟨equal₁, tier₁⟩
  · rcases hyz with better₂ | ⟨equal₂, _⟩
    · exact Or.inl (priceTrans better₁ better₂)
    · exact Or.inl (equal₂ ▸ better₁)
  · rcases hyz with better₂ | ⟨equal₂, tier₂⟩
    · exact Or.inl (equal₁ ▸ better₂)
    · refine Or.inr ⟨equal₁.trans equal₂, ?_⟩
      rcases tier₁ with ⟨_, hiddenY⟩ | ⟨sameVis₁, earlier₁⟩
      · rcases tier₂ with ⟨visibleY, _⟩ | ⟨sameVis₂, _⟩
        · rw [hiddenY] at visibleY; cases visibleY
        · exact Or.inl ⟨by assumption, sameVis₂ ▸ hiddenY⟩
      · rcases tier₂ with ⟨visibleY, hiddenZ⟩ | ⟨sameVis₂, earlier₂⟩
        · exact Or.inl ⟨sameVis₁ ▸ visibleY, hiddenZ⟩
        · exact Or.inr ⟨sameVis₁.trans sameVis₂, lt_trans earlier₁ earlier₂⟩

theorem ordinary_priority_refines_price {Interest : Type c} {VenueTime : Type t} [LT VenueTime]
    (side : Side) (key : Interest → RankKey VenueTime) :
    Core.RefinesPrice side.toCore (fun interest => some (key interest).price)
      (fun x y => ordinaryPrecedes side (key x) (key y)) := by
  intro x y better
  exact Or.inl ((betterPrice_iff_core side _ _).mpr better)

/-- Every valid Nasdaq ordinary selection takes interest at the best eligible price. -/
theorem ordinary_selection_at_best_price {Interest : Type c} {VenueTime : Type t}
    [LT VenueTime] {selection : OrdinarySelection Interest VenueTime}
    (valid : selection.valid) {candidate : Interest} (mem : candidate ∈ selection.eligible) :
    ¬ betterPrice selection.side (selection.key candidate).price
      (selection.key selection.selected).price := by
  rw [betterPrice_iff_core]
  exact Core.selection_at_best_price
    (ordinary_priority_refines_price selection.side selection.key) valid mem

end MarketMath.Nasdaq.Equity4.Rule4757
