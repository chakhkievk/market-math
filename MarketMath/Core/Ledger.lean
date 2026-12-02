import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel

/-! # The ledger

The ledger is the first component of the market object. For every asset it records a
finitely supported signed position for every holder. A position is an element of an
arbitrary additive commutative group `G`. Signs are needed because the same object
represents both holdings and obligations, for example short positions and payables.

Nothing here assumes a finite set of holders or assets, integrality of quantities or
any particular currency. Finite support per asset is the only finiteness: at any
instant finitely many holders have nonzero positions in a given asset.

The main results are exact:

* the supply map is an additive group homomorphism;
* a movement preserves supply if and only if it is *balanced*;
* two ledgers are related by a balanced movement if and only if they have the same
  supply of every asset (`balanced_reachable_iff_supply_eq`).

So the set of ledgers reachable by internal transfers is exactly a fibre of the supply
map. Conservation is derived, not assumed, and external flows are accounted for exactly.
-/

namespace MarketMath.Core

universe h a g

/-- Positions of every holder in every asset. A movement (a change of positions) has
the same type, so ledgers and movements form one additive commutative group. -/
abbrev Positions (Holder : Type h) (Asset : Type a) (G : Type g) [AddCommGroup G] :=
  Asset → Holder →₀ G

noncomputable section

namespace Positions

variable {Holder : Type h} {Asset : Type a} {G : Type g} [AddCommGroup G]

/-- Sum of the positions of all holders in one asset. -/
def total : (Holder →₀ G) →+ G :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id G

@[simp] theorem total_single (holder : Holder) (amount : G) :
    total (Finsupp.single holder amount) = amount := by
  simp [total]

/-- The supply map: the aggregate position in each asset. -/
def supply : Positions Holder Asset G →+ (Asset → G) where
  toFun ledger asset := total (ledger asset)
  map_zero' := by
    funext asset
    simp
  map_add' x y := by
    funext asset
    simp

@[simp] theorem supply_apply (ledger : Positions Holder Asset G) (asset : Asset) :
    supply ledger asset = total (ledger asset) := rfl

/-- Balanced movements: those that create or destroy no aggregate quantity of any
asset. This is the kernel of the supply map, hence an additive subgroup. -/
def balanced : AddSubgroup (Positions Holder Asset G) :=
  (supply : Positions Holder Asset G →+ (Asset → G)).ker

theorem mem_balanced {movement : Positions Holder Asset G} :
    movement ∈ balanced ↔ ∀ asset, total (movement asset) = 0 := by
  constructor
  · intro h asset
    exact congrFun (AddMonoidHom.mem_ker.mp h) asset
  · intro h
    apply AddMonoidHom.mem_ker.mpr
    funext asset
    exact h asset

/-- Applying any movement changes supply by exactly the movement's own supply. This
is the general bookkeeping identity; conservation is the balanced special case. -/
theorem supply_after (ledger movement : Positions Holder Asset G) :
    supply (ledger + movement) = supply ledger + supply movement :=
  map_add supply ledger movement

theorem supply_preserved_iff (ledger movement : Positions Holder Asset G) :
    supply (ledger + movement) = supply ledger ↔ movement ∈ balanced := by
  rw [supply_after]
  constructor
  · intro h
    exact AddMonoidHom.mem_ker.mpr (add_eq_left.mp h)
  · intro h
    rw [AddMonoidHom.mem_ker.mp h, add_zero]

/-- Exact characterisation of internal reachability: one ledger is obtained from another
by a balanced movement iff the two have the same supply of every asset. -/
theorem balanced_reachable_iff_supply_eq (before after : Positions Holder Asset G) :
    (∃ movement ∈ balanced, after = before + movement) ↔ supply after = supply before := by
  constructor
  · rintro ⟨movement, hm, rfl⟩
    exact (supply_preserved_iff before movement).mpr hm
  · intro h
    refine ⟨after - before, ?_, by abel⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [map_sub, h, sub_self]

section Transfer

variable [DecidableEq Asset]

/-- A movement of `amount` of one asset from `source` to `target`. -/
def transfer (asset : Asset) (source target : Holder) (amount : G) : Positions Holder Asset G :=
  Pi.single asset (Finsupp.single target amount - Finsupp.single source amount)

theorem transfer_balanced (asset : Asset) (source target : Holder) (amount : G) :
    transfer asset source target amount ∈ balanced := by
  rw [mem_balanced]
  intro other
  by_cases same : other = asset
  · subst same
    simp [transfer, map_sub]
  · simp [transfer, same]

end Transfer

end Positions

end

end MarketMath.Core
