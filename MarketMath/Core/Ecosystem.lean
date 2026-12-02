import MarketMath.Core.Market

/-! # A market of many venues

Real markets are ecosystems: several venues, each with its own rulebook, joined by
national rules. Here every order rests at one venue (`venueOf`). The ecosystem is
itself a `Venue`, so every universal theorem holds for it:

* an order's own events (submit, cancel, reduce) follow its venue's rulebook;
* a trade pairs two orders of the same venue and follows that venue's rulebook;
* **order protection** (in the spirit of Regulation NMS Rule 611): a trade may not
  trade through a protected quotation resting at another venue in the same instrument,
  unless that quotation is being swept by an intermarket sweep order (`isoSweep`).
  This is the intermarket-sweep exception of Rule 611(b).

Results:

* `trade_at_one_venue`: every trade executes inside a single venue, under its rules;
* `trade_within_protected_quotes`: every trade price is at least every protected bid
  and at most every protected offer resting at other venues. The national best bid
  and offer emerge as bounds on every execution;
* `crossed_protected_market_freezes`: if a protected bid at one venue is above a
  protected offer at another, and neither is being swept, no trade can occur at any
  third venue;
* `trade_through_requires_sweep`: any protected quotation a trade goes through is being
  swept by an intermarket sweep order.
-/

namespace MarketMath.Core

universe d h a k w

structure Ecosystem (Id : Type d) (Holder : Type h) (Asset : Type a) (K : Type k) [AddCommGroup K]
    (V : Type w) where
  venueOf : Id → V
  rulebook : V → Venue Id Holder Asset K
  /-- Which orders carry protected quotations at a state. -/
  protectedAt : State Id Holder Asset K → Id → Prop
  /-- Evidence that, with this event, an intermarket sweep order is routed against the
  protected quotation of the given order. -/
  isoSweep : State Id Holder Asset K → Event Id Holder Asset K → Id → Prop

namespace Ecosystem

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k} {V : Type w}

/-- No protected quotation at another venue is traded through at `price`. -/
def NoTradeThrough [AddCommGroup K] [LE K] (eco : Ecosystem Id Holder Asset K V)
    (state : State Id Holder Asset K) (event : Event Id Holder Asset K) (here : V)
    (instrument quote : Asset) (price : K) : Prop :=
  ∀ id ∈ state.live, eco.venueOf id ≠ here → eco.protectedAt state id →
    (state.order id).instrument = instrument → (state.order id).quote = quote →
    ∀ limit, (state.order id).limit = some limit →
      (((state.order id).side = .buy → limit ≤ price) ∧
        ((state.order id).side = .sell → price ≤ limit)) ∨ eco.isoSweep state event id

/-- The ecosystem's rule on universal events. -/
def rule [AddCommGroup K] [LE K] (eco : Ecosystem Id Holder Asset K V) (state : State Id Holder Asset K) :
    Event Id Holder Asset K → State Id Holder Asset K → Prop
  | .trade buyer seller price quantity, next =>
      eco.venueOf buyer = eco.venueOf seller ∧
        (eco.rulebook (eco.venueOf buyer)).rule state (.trade buyer seller price quantity) next ∧
        eco.NoTradeThrough state (.trade buyer seller price quantity) (eco.venueOf buyer)
          (state.order buyer).instrument (state.order buyer).quote price
  | .submit id order, next => (eco.rulebook (eco.venueOf id)).rule state (.submit id order) next
  | .cancel id, next => (eco.rulebook (eco.venueOf id)).rule state (.cancel id) next
  | .reduce id amount, next => (eco.rulebook (eco.venueOf id)).rule state (.reduce id amount) next
  | .flow _, _ => True

/-- The ecosystem as a venue. -/
def toVenue [AddCommGroup K] [LE K] (eco : Ecosystem Id Holder Asset K V) : Venue Id Holder Asset K :=
  ⟨eco.rule⟩

variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [LinearOrder K]

/-- Every trade executes inside one venue, under its rulebook. -/
theorem trade_at_one_venue (eco : Ecosystem Id Holder Asset K V)
    {state next : State Id Holder Asset K} {buyer seller : Id} {price quantity : K}
    (step : eco.toVenue.system.step state (.trade buyer seller price quantity) () next) :
    eco.venueOf buyer = eco.venueOf seller ∧
      (eco.rulebook (eco.venueOf buyer)).rule state (.trade buyer seller price quantity) next :=
  ⟨step.2.1, step.2.2.1⟩

/-- **The national best bid and offer bound every execution.** -/
theorem trade_within_protected_quotes (eco : Ecosystem Id Holder Asset K V)
    {state next : State Id Holder Asset K} {buyer seller : Id} {price quantity : K}
    (step : eco.toVenue.system.step state (.trade buyer seller price quantity) () next)
    {other : Id} (live : other ∈ state.live) (elsewhere : eco.venueOf other ≠ eco.venueOf buyer)
    (isProtected : eco.protectedAt state other)
    (sameInstrument : (state.order other).instrument = (state.order buyer).instrument)
    (sameQuote : (state.order other).quote = (state.order buyer).quote)
    {limit : K} (limited : (state.order other).limit = some limit)
    (notSwept : ¬ eco.isoSweep state (.trade buyer seller price quantity) other) :
    ((state.order other).side = .buy → limit ≤ price) ∧ ((state.order other).side = .sell → price ≤ limit) :=
  (step.2.2.2 other live elsewhere isProtected sameInstrument sameQuote limit limited).resolve_right
    notSwept

/-- **Trading through requires a sweep.** If a trade goes through a protected bid or
offer resting at another venue, that quotation is being swept by an intermarket sweep
order. -/
theorem trade_through_requires_sweep (eco : Ecosystem Id Holder Asset K V)
    {state next : State Id Holder Asset K} {buyer seller : Id} {price quantity : K}
    (step : eco.toVenue.system.step state (.trade buyer seller price quantity) () next)
    {other : Id} (live : other ∈ state.live) (elsewhere : eco.venueOf other ≠ eco.venueOf buyer)
    (isProtected : eco.protectedAt state other)
    (sameInstrument : (state.order other).instrument = (state.order buyer).instrument)
    (sameQuote : (state.order other).quote = (state.order buyer).quote)
    {limit : K} (limited : (state.order other).limit = some limit)
    (through : ((state.order other).side = .buy ∧ price < limit) ∨
      ((state.order other).side = .sell ∧ limit < price)) :
    eco.isoSweep state (.trade buyer seller price quantity) other := by
  rcases step.2.2.2 other live elsewhere isProtected sameInstrument sameQuote limit limited with
    ⟨bids, asks⟩ | swept
  · rcases through with ⟨side, lt⟩ | ⟨side, lt⟩
    · exact absurd (bids side) (not_le.mpr lt)
    · exact absurd (asks side) (not_le.mpr lt)
  · exact swept

/-- **A crossed protected market freezes every other venue.** -/
theorem crossed_protected_market_freezes (eco : Ecosystem Id Holder Asset K V)
    {state : State Id Holder Asset K} {bidder offerer : Id} {bid ask : K}
    (bidLive : bidder ∈ state.live) (offerLive : offerer ∈ state.live)
    (bidProtected : eco.protectedAt state bidder) (offerProtected : eco.protectedAt state offerer)
    (bidSide : (state.order bidder).side = .buy) (offerSide : (state.order offerer).side = .sell)
    (bidLimit : (state.order bidder).limit = some bid) (offerLimit : (state.order offerer).limit = some ask)
    (crossed : ask < bid)
    {buyer seller : Id} {price quantity : K} {next : State Id Holder Asset K}
    (bidInstrument : (state.order bidder).instrument = (state.order buyer).instrument)
    (bidQuote : (state.order bidder).quote = (state.order buyer).quote)
    (offerInstrument : (state.order offerer).instrument = (state.order buyer).instrument)
    (offerQuote : (state.order offerer).quote = (state.order buyer).quote)
    (notBidVenue : eco.venueOf bidder ≠ eco.venueOf buyer)
    (notOfferVenue : eco.venueOf offerer ≠ eco.venueOf buyer)
    (bidNotSwept : ¬ eco.isoSweep state (.trade buyer seller price quantity) bidder)
    (offerNotSwept : ¬ eco.isoSweep state (.trade buyer seller price quantity) offerer) :
    ¬ eco.toVenue.system.step state (.trade buyer seller price quantity) () next := by
  intro step
  have low := (trade_within_protected_quotes eco step bidLive notBidVenue bidProtected bidInstrument
    bidQuote bidLimit bidNotSwept).1 bidSide
  have high := (trade_within_protected_quotes eco step offerLive notOfferVenue offerProtected
    offerInstrument offerQuote offerLimit offerNotSwept).2 offerSide
  exact absurd (lt_of_le_of_lt high crossed) (not_lt.mpr low)

end Ecosystem
end MarketMath.Core
