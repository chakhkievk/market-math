import Mathlib.Algebra.Order.Ring.Defs

/-! # Orders

An order is a standing, conditional offer by one holder to exchange one asset (the
instrument) for another (the quote asset) in a given direction, for at most a given
quantity, at any price the order *accepts*.

Price and quantity live in one ordered commutative ring `K`. Multiplying price by
quantity gives a quote-asset amount, so they must share a carrier with a
multiplication; `K` can be `ℚ`, `ℤ`-scaled ticks, `ℝ`, or any other exact ordered ring.

A missing limit (`limit = none`) is an order that accepts every price, the abstract
content of a market order. Market orders are therefore not a separate primitive.
-/

namespace MarketMath.Core

universe h a k

inductive Side
  | buy
  | sell
  deriving DecidableEq, Repr

def Side.opposite : Side → Side
  | .buy => .sell
  | .sell => .buy

@[simp] theorem Side.opposite_opposite (side : Side) : side.opposite.opposite = side := by
  cases side <;> rfl

structure Order (Holder : Type h) (Asset : Type a) (K : Type k) where
  owner : Holder
  /-- The asset being bought or sold. -/
  instrument : Asset
  /-- The asset paid or received per unit of the instrument. -/
  quote : Asset
  side : Side
  /-- The worst acceptable price, if any. -/
  limit : Option K
  /-- The maximal total quantity the owner commits to. -/
  quantity : K

namespace Order

variable {Holder : Type h} {Asset : Type a} {K : Type k}

/-- The prices at which an order is willing to trade. A buyer accepts any price at or
below its limit; a seller any price at or above it. -/
def Accepts [LE K] (order : Order Holder Asset K) (price : K) : Prop :=
  match order.side, order.limit with
  | _, none => True
  | .buy, some limit => price ≤ limit
  | .sell, some limit => limit ≤ price

/-- Two orders can face each other: same instrument and quote asset, opposite sides. -/
def Opposes (buyer seller : Order Holder Asset K) : Prop :=
  buyer.side = .buy ∧ seller.side = .sell ∧
    buyer.instrument = seller.instrument ∧ buyer.quote = seller.quote

/-- Strict price priority among orders on the same side. A higher bid or a lower offer
is better. An unlimited order is better than every limited order on its side. -/
def BetterPrice [LT K] (side : Side) : Option K → Option K → Prop
  | none, some _ => True
  | some candidate, some other =>
      match side with
      | .buy => other < candidate
      | .sell => candidate < other
  | _, none => False

theorem BetterPrice.irrefl [Preorder K] (side : Side) (price : Option K) :
    ¬ BetterPrice side price price := by
  cases price with
  | none => simp [BetterPrice]
  | some p => cases side <;> simp [BetterPrice]

theorem BetterPrice.trans [Preorder K] {side : Side} {x y z : Option K}
    (hxy : BetterPrice side x y) (hyz : BetterPrice side y z) : BetterPrice side x z := by
  cases x <;> cases y <;> cases z <;> cases side <;>
    simp_all [BetterPrice] <;> first | exact lt_trans hyz hxy | exact lt_trans hxy hyz

end Order
end MarketMath.Core
