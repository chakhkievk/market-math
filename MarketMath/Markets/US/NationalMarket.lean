import MarketMath.Core.Ecosystem
import MarketMath.Markets.US.Nasdaq.Equity4.CoreAuction

/-! # The US national market as an instance of the universal object

The national market is an `Ecosystem`. One of its venues is Nasdaq with the full venue
rule built in `Nasdaq.Equity4.CoreAuction`: continuous-market evidence (quotes, Reg SHO,
LULD, Rule 4121), crosses and same-security trading. Every other venue keeps its own
rulebook, supplied as a parameter. National order protection binds all of them.

Every theorem about the universal market, about venues and about ecosystems therefore
holds for this instance. Two consequences are stated explicitly:

* `nasdaq_trade_obeys_nasdaq`: a trade executed at Nasdaq satisfies the Nasdaq venue
  rule, crosses included;
* `nasdaq_trade_within_national_quotes`: and it does not trade through any protected
  quotation at another venue, unless that quotation is being swept by an intermarket
  sweep order.
-/

namespace MarketMath.US

open MarketMath.Core MarketMath.Nasdaq.Equity4 MarketMath.Nasdaq.Equity4.CoreAuction

universe u v h a d w

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable {Day : Type d} {V : Type w}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

/-- The national market: Nasdaq at `nasdaq`, other venues with their own rulebooks. -/
def nationalMarket (nasdaq : V) [DecidableEq V] (env : AuctionEnvironment OrderId Holder Asset Day)
    (others : V → Venue (Sigma OrderId) Holder Asset ℚ) (venueOf : Sigma OrderId → V)
    (protectedAt : State (Sigma OrderId) Holder Asset ℚ → Sigma OrderId → Prop)
    (isoSweep : State (Sigma OrderId) Holder Asset ℚ → Core.Event (Sigma OrderId) Holder Asset ℚ →
      Sigma OrderId → Prop) :
    Ecosystem (Sigma OrderId) Holder Asset ℚ V :=
  ⟨venueOf, fun venue => if venue = nasdaq then withCrosses env else others venue, protectedAt, isoSweep⟩

variable [DecidableEq V]

theorem nasdaq_trade_obeys_nasdaq {nasdaq : V} {env : AuctionEnvironment OrderId Holder Asset Day}
    {others : V → Venue (Sigma OrderId) Holder Asset ℚ} {venueOf : Sigma OrderId → V}
    {protectedAt : State (Sigma OrderId) Holder Asset ℚ → Sigma OrderId → Prop}
    {isoSweep : State (Sigma OrderId) Holder Asset ℚ → Core.Event (Sigma OrderId) Holder Asset ℚ →
      Sigma OrderId → Prop}
    {state next : State (Sigma OrderId) Holder Asset ℚ} {buyer seller : Sigma OrderId} {price quantity : ℚ}
    (atNasdaq : venueOf buyer = nasdaq)
    (step : (nationalMarket nasdaq env others venueOf protectedAt isoSweep).toVenue.system.step state
      (.trade buyer seller price quantity) () next) :
    (withCrosses env).rule state (.trade buyer seller price quantity) next := by
  have local_ := (Ecosystem.trade_at_one_venue _ step).2
  simpa [nationalMarket, atNasdaq] using local_

theorem nasdaq_trade_within_national_quotes {nasdaq : V} {env : AuctionEnvironment OrderId Holder Asset Day}
    {others : V → Venue (Sigma OrderId) Holder Asset ℚ} {venueOf : Sigma OrderId → V}
    {protectedAt : State (Sigma OrderId) Holder Asset ℚ → Sigma OrderId → Prop}
    {isoSweep : State (Sigma OrderId) Holder Asset ℚ → Core.Event (Sigma OrderId) Holder Asset ℚ →
      Sigma OrderId → Prop}
    {state next : State (Sigma OrderId) Holder Asset ℚ} {buyer seller : Sigma OrderId} {price quantity : ℚ}
    (step : (nationalMarket nasdaq env others venueOf protectedAt isoSweep).toVenue.system.step state
      (.trade buyer seller price quantity) () next)
    {other : Sigma OrderId} (live : other ∈ state.live) (elsewhere : venueOf other ≠ venueOf buyer)
    (isProtected : protectedAt state other)
    (sameInstrument : (state.order other).instrument = (state.order buyer).instrument)
    (sameQuote : (state.order other).quote = (state.order buyer).quote)
    {limit : ℚ} (limited : (state.order other).limit = some limit)
    (notCrossed : ¬ (nationalMarket nasdaq env others venueOf protectedAt isoSweep).ProtectedCrossed state
      (state.order buyer).instrument (state.order buyer).quote)
    (notSwept : ¬ isoSweep state (.trade buyer seller price quantity) other) :
    ((state.order other).side = .buy → limit ≤ price) ∧ ((state.order other).side = .sell → price ≤ limit) :=
  Ecosystem.trade_within_protected_quotes _ step live elsewhere isProtected sameInstrument sameQuote limited
    notCrossed notSwept

end MarketMath.US
