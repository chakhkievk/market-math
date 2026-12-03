import MarketMath.Core.Trade
import Mathlib.Tactic.Ring

/-! # Self-financing is a ledger fact

In `Binomial.lean` a hedger's wealth follows `W' = Δ S' + (W - Δ S) R`. Here this
recursion is derived from the universal market ledger instead of being assumed.

* A trade at price `p` changes the buyer's position by `+q` units of the instrument and
  `-p q` of the quote asset, and the seller's by the opposite (`buyer_positions`,
  `seller_positions`).
* Hence a holder's wealth marked at the trade price, `units * p + money`, is unchanged by
  any trade it takes part in, on either side (`marked_wealth_buyer`, `marked_wealth_seller`).
  Rebalancing at the quoted price is self-financing.
* Interest is an external flow of `(R - 1) * money` into the money position
  (`interest_flow`), so money grows by the factor `R`.

Between rebalances the units are fixed, the price moves from `S` to `S'`, and money
grows by `R`. Marked wealth therefore goes from `Δ S + M` to `Δ S' + M R`, which is
exactly the recursion with `M = W - Δ S`.
-/

namespace MarketMath.Pricing.Ledger

open MarketMath.Core

variable {Holder Asset K : Type*} [DecidableEq Asset] [CommRing K]

/-- Units of `asset` held by `holder`. -/
def holding (ledger : Positions Holder Asset K) (holder : Holder) (asset : Asset) : K :=
  ledger asset holder

set_option linter.unusedSimpArgs false in
theorem buyer_positions (ledger : Positions Holder Asset K) (trade : Trade Holder Asset K)
    (distinct : trade.buyer.owner ≠ trade.seller.owner)
    (assets : trade.buyer.instrument ≠ trade.buyer.quote) :
    holding (ledger + trade.movement) trade.buyer.owner trade.buyer.instrument =
        holding ledger trade.buyer.owner trade.buyer.instrument + trade.quantity ∧
      holding (ledger + trade.movement) trade.buyer.owner trade.buyer.quote =
        holding ledger trade.buyer.owner trade.buyer.quote - trade.price * trade.quantity := by
  constructor <;>
    (simp [holding, Trade.movement, Positions.transfer, Pi.single_apply, Finsupp.single_apply,
      assets, Ne.symm assets, distinct, Ne.symm distinct]; try ring)

set_option linter.unusedSimpArgs false in
theorem seller_positions (ledger : Positions Holder Asset K) (trade : Trade Holder Asset K)
    (distinct : trade.buyer.owner ≠ trade.seller.owner)
    (assets : trade.buyer.instrument ≠ trade.buyer.quote) :
    holding (ledger + trade.movement) trade.seller.owner trade.buyer.instrument =
        holding ledger trade.seller.owner trade.buyer.instrument - trade.quantity ∧
      holding (ledger + trade.movement) trade.seller.owner trade.buyer.quote =
        holding ledger trade.seller.owner trade.buyer.quote + trade.price * trade.quantity := by
  constructor <;>
    (simp [holding, Trade.movement, Positions.transfer, Pi.single_apply, Finsupp.single_apply,
      assets, Ne.symm assets, distinct, Ne.symm distinct]; try ring)

/-- Marked at the trade price, the buyer's wealth does not change. -/
theorem marked_wealth_buyer (ledger : Positions Holder Asset K) (trade : Trade Holder Asset K)
    (distinct : trade.buyer.owner ≠ trade.seller.owner)
    (assets : trade.buyer.instrument ≠ trade.buyer.quote) :
    holding (ledger + trade.movement) trade.buyer.owner trade.buyer.instrument * trade.price +
        holding (ledger + trade.movement) trade.buyer.owner trade.buyer.quote =
      holding ledger trade.buyer.owner trade.buyer.instrument * trade.price +
        holding ledger trade.buyer.owner trade.buyer.quote := by
  obtain ⟨units, money⟩ := buyer_positions ledger trade distinct assets
  rw [units, money]
  ring

/-- Marked at the trade price, the seller's wealth does not change. -/
theorem marked_wealth_seller (ledger : Positions Holder Asset K) (trade : Trade Holder Asset K)
    (distinct : trade.buyer.owner ≠ trade.seller.owner)
    (assets : trade.buyer.instrument ≠ trade.buyer.quote) :
    holding (ledger + trade.movement) trade.seller.owner trade.buyer.instrument * trade.price +
        holding (ledger + trade.movement) trade.seller.owner trade.buyer.quote =
      holding ledger trade.seller.owner trade.buyer.instrument * trade.price +
        holding ledger trade.seller.owner trade.buyer.quote := by
  obtain ⟨units, money⟩ := seller_positions ledger trade distinct assets
  rw [units, money]
  ring

/-- Interest as an external flow: `(R - 1) * money` paid into the money position. -/
noncomputable def interest (ledger : Positions Holder Asset K) (holder : Holder) (money : Asset)
    (R : K) : Positions Holder Asset K :=
  Pi.single money (Finsupp.single holder ((R - 1) * holding ledger holder money))

theorem interest_flow (ledger : Positions Holder Asset K) (holder : Holder) (money : Asset) (R : K) :
    holding (ledger + interest ledger holder money R) holder money = holding ledger holder money * R := by
  simp [holding, interest]
  ring

end MarketMath.Pricing.Ledger
