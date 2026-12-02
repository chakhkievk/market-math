import MarketMath.Core.Ledger
import MarketMath.Core.Order
import Mathlib.Tactic.Ring

/-! # Trades

A trade is the meeting of a buy order and a sell order at one price for one quantity.
Its effect on the ledger is a pair of transfers: the instrument moves from seller to
buyer and `price * quantity` of the quote asset moves from buyer to seller.

Facts proved here, without any equilibrium or behavioural assumption:

* every trade is a balanced movement, so trading never changes any asset's supply;
* a price acceptable to both sides exists iff the orders *cross*
  (`exists_common_price_iff_crosses`);
* no participant trades beyond its limit (`buyer_pays_at_most`, `seller_receives_at_least`);
* the total limit surplus of a trade is `(bid limit - ask limit) * quantity` whatever
  the price, so the price only divides a fixed surplus (`surplus_split`).
-/

namespace MarketMath.Core

universe h a k

variable {Holder : Type h} {Asset : Type a} {K : Type k}

structure Trade (Holder : Type h) (Asset : Type a) (K : Type k) where
  buyer : Order Holder Asset K
  seller : Order Holder Asset K
  price : K
  quantity : K

namespace Trade

/-- A trade is admissible against the remaining quantities of its two orders when the
orders face each other, the quantity is positive and available on both sides, and
both orders accept the price. Venue rules can only restrict this relation further. -/
def Admissible [CommRing K] [PartialOrder K] (trade : Trade Holder Asset K)
    (buyerRemaining sellerRemaining : K) : Prop :=
  Order.Opposes trade.buyer trade.seller ∧ 0 < trade.quantity ∧
    trade.quantity ≤ buyerRemaining ∧ trade.quantity ≤ sellerRemaining ∧
    trade.buyer.Accepts trade.price ∧ trade.seller.Accepts trade.price

variable [DecidableEq Asset] [CommRing K]

/-- The ledger movement of a trade. -/
noncomputable def movement (trade : Trade Holder Asset K) : Positions Holder Asset K :=
  Positions.transfer trade.buyer.instrument trade.seller.owner trade.buyer.owner trade.quantity +
    Positions.transfer trade.buyer.quote trade.buyer.owner trade.seller.owner
      (trade.price * trade.quantity)

theorem movement_balanced (trade : Trade Holder Asset K) :
    trade.movement ∈ Positions.balanced :=
  add_mem (Positions.transfer_balanced _ _ _ _) (Positions.transfer_balanced _ _ _ _)

theorem supply_unchanged (trade : Trade Holder Asset K) (ledger : Positions Holder Asset K) :
    Positions.supply (ledger + trade.movement) = Positions.supply ledger :=
  (Positions.supply_preserved_iff ledger trade.movement).mpr trade.movement_balanced

end Trade

namespace Order

/-- Two limit conditions are compatible when the bid limit is not below the ask limit.
An unlimited side is compatible with everything. -/
def Crosses [LE K] (buyer seller : Order Holder Asset K) : Prop :=
  match buyer.limit, seller.limit with
  | some bid, some ask => ask ≤ bid
  | _, _ => True

variable [CommRing K] [LinearOrder K]

theorem exists_common_price_iff_crosses (buyer seller : Order Holder Asset K)
    (buys : buyer.side = .buy) (sells : seller.side = .sell) :
    (∃ price, buyer.Accepts price ∧ seller.Accepts price) ↔ buyer.Crosses seller := by
  obtain ⟨o₁, i₁, q₁, s₁, l₁, n₁⟩ := buyer
  obtain ⟨o₂, i₂, q₂, s₂, l₂, n₂⟩ := seller
  simp only at buys sells
  subst buys sells
  cases l₁ with
  | none =>
      cases l₂ with
      | none => simp [Accepts, Crosses]
      | some ask => exact ⟨fun _ => trivial, fun _ => ⟨ask, trivial, le_refl ask⟩⟩
  | some bid =>
      cases l₂ with
      | none => exact ⟨fun _ => trivial, fun _ => ⟨bid, le_refl bid, trivial⟩⟩
      | some ask =>
          simp only [Accepts, Crosses]
          constructor
          · rintro ⟨price, below, above⟩
            exact le_trans above below
          · intro crossed
            exact ⟨ask, crossed, le_refl ask⟩

end Order

namespace Trade

variable [CommRing K] [LinearOrder K]

theorem admissible_crosses {trade : Trade Holder Asset K} {rb rs : K}
    (h : trade.Admissible rb rs) : trade.buyer.Crosses trade.seller :=
  (Order.exists_common_price_iff_crosses trade.buyer trade.seller h.1.1 h.1.2.1).mp
    ⟨trade.price, h.2.2.2.2⟩

variable [IsStrictOrderedRing K]

/-- A buyer with limit `bid` never pays more than `bid` per unit. -/
theorem buyer_pays_at_most {trade : Trade Holder Asset K} {rb rs bid : K}
    (h : trade.Admissible rb rs) (limited : trade.buyer.limit = some bid) :
    trade.price * trade.quantity ≤ bid * trade.quantity := by
  have accepts := h.2.2.2.2.1
  have buys := h.1.1
  simp only [Order.Accepts, buys, limited] at accepts
  exact mul_le_mul_of_nonneg_right accepts h.2.1.le

/-- A seller with limit `ask` never receives less than `ask` per unit. -/
theorem seller_receives_at_least {trade : Trade Holder Asset K} {rb rs ask : K}
    (h : trade.Admissible rb rs) (limited : trade.seller.limit = some ask) :
    ask * trade.quantity ≤ trade.price * trade.quantity := by
  have accepts := h.2.2.2.2.2
  have sells := h.1.2.1
  simp only [Order.Accepts, sells, limited] at accepts
  exact mul_le_mul_of_nonneg_right accepts h.2.1.le

/-- The two limit surpluses are nonnegative and add up to a price-independent total. -/
theorem surplus_split {trade : Trade Holder Asset K} {rb rs bid ask : K}
    (h : trade.Admissible rb rs) (bidLimit : trade.buyer.limit = some bid)
    (askLimit : trade.seller.limit = some ask) :
    0 ≤ (bid - trade.price) * trade.quantity ∧ 0 ≤ (trade.price - ask) * trade.quantity ∧
      (bid - trade.price) * trade.quantity + (trade.price - ask) * trade.quantity =
        (bid - ask) * trade.quantity := by
  refine ⟨?_, ?_, by ring⟩
  · rw [sub_mul, sub_nonneg]; exact buyer_pays_at_most h bidLimit
  · rw [sub_mul, sub_nonneg]; exact seller_receives_at_least h askLimit

end Trade
end MarketMath.Core
