import MarketMath.Markets.US.Nasdaq.Equity4.CoreRefinement
import MarketMath.Markets.US.Nasdaq.Equity4.MinimumQuantityBook
import Mathlib.Algebra.Order.Ring.Rat

/-! # Nasdaq Minimum Quantity (Rule 4703(e)) on the universal market

A resting order with a posted minimum executes only against an incoming order at least
as large as the *effective* minimum, `min(minimum, own remaining)`, and only in fills at
least that large. This is a venue rule on universal trades. The environment says which
live orders are resting and what minimum each carries.

Proved:

* the rational gate agrees exactly with the Nasdaq whole-share gate
  `restingCanExecute (residualMinimum …)` of `MinimumQuantityBook.withRestingMinimum`
  (`gate_agrees_with_nasdaq`);
* a resting minimum blocks every trade with a smaller incoming order
  (`minimum_blocks_small_incoming`), and every trade against such an order is at least
  the effective minimum (`trade_meets_effective_minimum`);
* Minimum Quantity is another source of persistent crossed books. A crossing pair can
  be quiescent on this venue although the universal market trades it (witness in
  `Examples/NasdaqReserveMinimum`).

Scope: the entry-time aggregate/individual scans and MIDP route returns keep their own
modules. This file covers the continuing resting attribute.
-/

namespace MarketMath.Nasdaq.Equity4.CoreMinimumQuantity

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement MarketMath.Nasdaq.Equity4.MinimumQuantity

universe u v h a

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

abbrev CState (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a) :=
  State (Sigma OrderId) Holder Asset ℚ

structure Environment (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a) where
  /-- The posted minimum of an order, if any. -/
  minimumAt : CState OrderId Holder Asset → (security : Security) → OrderId security → Option ℕ
  /-- Which live orders are resting on the book at the state. -/
  resting : CState OrderId Holder Asset → Sigma OrderId → Prop

def effectiveMinimum (minimum : ℕ) (remaining : ℚ) : ℚ := min (minimum : ℚ) remaining

omit [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset] in
theorem effectiveMinimum_cast (minimum remaining : ℕ) :
    effectiveMinimum minimum remaining = (residualMinimum minimum remaining : ℚ) := by
  simp only [effectiveMinimum, residualMinimum]
  rcases le_total minimum remaining with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]

/-- The gate for one resting leg against the other leg as incoming. -/
def LegClears (env : Environment OrderId Holder Asset) (state : CState OrderId Holder Asset)
    (security : Security) (resting incoming : OrderId security) (quantity : ℚ) : Prop :=
  env.resting state ⟨security, resting⟩ →
    match env.minimumAt state security resting with
    | none => True
    | some minimum =>
        effectiveMinimum minimum (state.remaining ⟨security, resting⟩) ≤
            state.remaining ⟨security, incoming⟩ ∧
          effectiveMinimum minimum (state.remaining ⟨security, resting⟩) ≤ quantity

omit [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset] in
/-- On whole-share quantities the gate is exactly Nasdaq's `withRestingMinimum` gate. -/
theorem gate_agrees_with_nasdaq (minimum restingShares incomingShares amount : ℕ) :
    (effectiveMinimum minimum restingShares ≤ incomingShares ∧
        effectiveMinimum minimum restingShares ≤ amount) ↔
      (restingCanExecute (residualMinimum minimum restingShares) incomingShares ∧
        residualMinimum minimum restingShares ≤ amount) := by
  rw [effectiveMinimum_cast]
  simp only [restingCanExecute]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def rule (env : Environment OrderId Holder Asset) (state : CState OrderId Holder Asset) :
    Core.Event (Sigma OrderId) Holder Asset ℚ → CState OrderId Holder Asset → Prop
  | .trade buyer seller _ quantity, _ =>
      ∃ security, ∃ i r : OrderId security, buyer = ⟨security, i⟩ ∧ seller = ⟨security, r⟩ ∧
        LegClears env state security i r quantity ∧ LegClears env state security r i quantity
  | _, _ => True

/-- Minimum Quantity over a base venue. -/
def venue (base : Venue (Sigma OrderId) Holder Asset ℚ) (env : Environment OrderId Holder Asset) :
    Venue (Sigma OrderId) Holder Asset ℚ :=
  CoreRefinement.venue fun state event next => base.rule state event next ∧ rule env state event next

theorem legs_clear {base : Venue (Sigma OrderId) Holder Asset ℚ} {env : Environment OrderId Holder Asset}
    {before after : CState OrderId Holder Asset} {security : Security} {buyer seller : OrderId security}
    {price quantity : ℚ}
    (step : (venue base env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    LegClears env before security buyer seller quantity ∧
      LegClears env before security seller buyer quantity := by
  obtain ⟨_, _, _, sec, i, r, hb, hs, clears⟩ := step
  obtain ⟨rfl, hb'⟩ := Sigma.mk.inj_iff.mp hb
  obtain ⟨-, hs'⟩ := Sigma.mk.inj_iff.mp hs
  have hb'' := eq_of_heq hb'
  have hs'' := eq_of_heq hs'
  subst hb'' hs''
  exact clears

/-- A resting minimum blocks every trade with a smaller incoming order. -/
theorem minimum_blocks_small_incoming {base : Venue (Sigma OrderId) Holder Asset ℚ}
    {env : Environment OrderId Holder Asset} {before after : CState OrderId Holder Asset}
    {security : Security} {resting incoming : OrderId security} {minimum : ℕ} {price quantity : ℚ}
    (isResting : env.resting before ⟨security, resting⟩)
    (posted : env.minimumAt before security resting = some minimum)
    (small : before.remaining ⟨security, incoming⟩ <
      effectiveMinimum minimum (before.remaining ⟨security, resting⟩)) :
    ¬ (venue base env).system.step before
        (.trade ⟨security, incoming⟩ ⟨security, resting⟩ price quantity) () after ∧
      ¬ (venue base env).system.step before
        (.trade ⟨security, resting⟩ ⟨security, incoming⟩ price quantity) () after := by
  constructor
  · intro step
    have gate := (legs_clear step).2 isResting
    rw [posted] at gate
    exact absurd gate.1 (not_le.mpr small)
  · intro step
    have gate := (legs_clear step).1 isResting
    rw [posted] at gate
    exact absurd gate.1 (not_le.mpr small)

/-- Every trade against a resting minimum order is at least its effective minimum. -/
theorem trade_meets_effective_minimum {base : Venue (Sigma OrderId) Holder Asset ℚ}
    {env : Environment OrderId Holder Asset} {before after : CState OrderId Holder Asset}
    {security : Security} {buyer seller : OrderId security} {minimum : ℕ} {price quantity : ℚ}
    (step : (venue base env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after)
    {resting : OrderId security} (leg : resting = buyer ∨ resting = seller)
    (isResting : env.resting before ⟨security, resting⟩)
    (posted : env.minimumAt before security resting = some minimum) :
    effectiveMinimum minimum (before.remaining ⟨security, resting⟩) ≤ quantity := by
  obtain ⟨clearsBuyer, clearsSeller⟩ := legs_clear step
  rcases leg with rfl | rfl
  · have gate := clearsBuyer isResting
    rw [posted] at gate
    exact gate.2
  · have gate := clearsSeller isResting
    rw [posted] at gate
    exact gate.2

end MarketMath.Nasdaq.Equity4.CoreMinimumQuantity
