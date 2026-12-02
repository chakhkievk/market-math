import MarketMath.Markets.US.Regulation.OrderProtection

/-! 17 CFR 242.600(b)(47). The marked limit order and any covering orders share
one dispatch batch. The quote snapshot, quote sizes and batch identification are
evidence. The test is about quantities routed for execution. -/

namespace MarketMath.US.RegNMS

structure SweepLimit (Security Center : Type*) where
  security : Security
  center : Center
  side : StoppedSide
  limit : Rat
  markedISO : Prop

def SweepLimit.targets {Security Center : Type*} (order : SweepLimit Security Center)
    (quote : Quotation Security Center) (stock : Security → Prop) : Prop :=
  quote.security = order.security ∧ quote.center ≠ order.center ∧ quote.protectedQuote stock ∧
    superiorQuotePrice quote.side order.limit quote.price ∧
    match order.side with
    | .buy => quote.side = .offer
    | .sell => quote.side = .bid

structure SweepDispatch (Security Center QuoteKey : Type*) where
  quote : QuoteKey → Quotation Security Center
  atDispatch : Set QuoteKey
  displayed : QuoteKey → Nat
  /-- Total quantity of additional limit orders marked ISO, routed in this
  dispatch batch against this quote, with terms eligible to execute against it. -/
  additionalISOQuantity : QuoteKey → Nat

def SweepDispatch.satisfies600 {Security Center QuoteKey : Type*}
    (batch : SweepDispatch Security Center QuoteKey) (order : SweepLimit Security Center)
    (stock : Security → Prop) : Prop :=
  stock order.security ∧ order.markedISO ∧
    ∀ ⦃key⦄, key ∈ batch.atDispatch → order.targets (batch.quote key) stock →
      batch.displayed key ≤ batch.additionalISOQuantity key

theorem undersized_dispatch_is_not_an_iso {Security Center QuoteKey : Type*}
    {batch : SweepDispatch Security Center QuoteKey} {order : SweepLimit Security Center}
    {stock : Security → Prop} {key : QuoteKey} (present : key ∈ batch.atDispatch)
    (target : order.targets (batch.quote key) stock)
    (shortfall : batch.additionalISOQuantity key < batch.displayed key) :
    ¬ batch.satisfies600 order stock :=
  fun qualified => Nat.not_lt_of_ge (qualified.2.2 present target) shortfall

theorem buy_iso_targets_offers {Security Center : Type*} {order : SweepLimit Security Center}
    {quote : Quotation Security Center} {stock : Security → Prop} (buy : order.side = .buy)
    (target : order.targets quote stock) : quote.side = .offer := by
  simpa [buy] using target.2.2.2.2

theorem iso_covering_orders_target_other_centers {Security Center : Type*}
    {order : SweepLimit Security Center} {quote : Quotation Security Center}
    {stock : Security → Prop} (target : order.targets quote stock) :
    quote.center ≠ order.center := target.2.1

end MarketMath.US.RegNMS
