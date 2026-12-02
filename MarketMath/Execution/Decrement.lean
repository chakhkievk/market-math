import Mathlib.Algebra.Group.Monoid
import Mathlib.Basic.ExistsUnique

namespace MarketMath
universe q

/-- Additive quantity balance on one order across a single execution. -/
def Debits {Q : Type q} [Add Q] (before executed remaining : Q) : Prop :=
  remaining + executed = before

namespace Debits

variable {Q : Type q} [AddCancelCommMonoid Q]

/-- Existence of a residual defines the domain of the partial quantity update. -/
def InDomain (before executed : Q) : Prop :=
  ∃ remaining, Debits before executed remaining

theorem remaining_unique {before executed x y : Q}
    (hx : Debits before executed x) (hy : Debits before executed y) : x = y :=
  add_right_cancel (hx.trans hy.symm)

theorem existsUnique_iff_domain {before executed : Q} :
    (∃! remaining, Debits before executed remaining) ↔ InDomain before executed := by
  constructor
  · intro ⟨remaining, h, _⟩
    exact ⟨remaining, h⟩
  · intro ⟨remaining, h⟩
    exact ⟨remaining, h, fun _ candidate => remaining_unique candidate h⟩

theorem remaining_zero_iff {before executed remaining : Q}
    (h : Debits before executed remaining) : remaining = 0 ↔ before = executed := by
  constructor
  · intro zero
    simpa [Debits, zero] using h.symm
  · intro full
    apply remaining_unique h
    simpa [Debits] using full.symm

theorem consecutive {before first middle second remaining : Q}
    (h₁ : Debits before first middle) (h₂ : Debits middle second remaining) :
    Debits before (second + first) remaining := by
  change remaining + (second + first) = before
  rw [← add_assoc, show remaining + second = middle from h₂]
  exact h₁

end Debits
end MarketMath
