import MarketMath.Core.Market

/-! # A market of many venues

Real markets are ecosystems: several venues, each with its own rulebook, joined by
national rules. Here every order rests at one venue (`venueOf`). The ecosystem is
itself a `Venue`, so every universal theorem holds for it:

* an order's own events (submit, cancel, reduce) follow its venue's rulebook;
* a trade pairs two orders of the same venue and follows that venue's rulebook;
* **order protection** (Regulation NMS Rule 611): a trade may not trade through a
  protected quotation resting at another venue in the same instrument, with two of the
  Rule 611(b) exceptions:
  - (b)(4) **crossed market**: no trade-through restriction applies while some
    protected bid is priced higher than some protected offer (`ProtectedCrossed`);
  - (b)(5)/(b)(6) **intermarket sweep**: the protected quotation traded through is being
    swept by an intermarket sweep order (`isoSweep`).

Results:

* `trade_at_one_venue`: every trade executes inside a single venue, under its rules;
* `trade_within_protected_quotes`: unless the protected market is crossed, every trade
  price is at least every protected bid and at most every protected offer resting at
  other venues. The national best bid and offer emerge as bounds on every execution;
* `crossed_market_lifts_protection`: while the protected market is crossed, order
  protection imposes nothing. A crossed national market does **not** freeze the other
  venues (`crossed_market_trade_allowed`). Only their own rulebooks constrain them;
* `trade_through_requires_sweep`: any protected quotation a trade goes through is being
  swept by an intermarket sweep order, or the protected market is crossed.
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

/-- Rule 611(b)(4): some protected bid is priced higher than some protected offer in the
instrument. -/
def ProtectedCrossed [AddCommGroup K] [LT K] (eco : Ecosystem Id Holder Asset K V)
    (state : State Id Holder Asset K) (instrument quote : Asset) : Prop :=
  ∃ bidder ∈ state.live, ∃ offerer ∈ state.live, eco.protectedAt state bidder ∧ eco.protectedAt state offerer ∧
    (state.order bidder).side = .buy ∧ (state.order offerer).side = .sell ∧
    (state.order bidder).instrument = instrument ∧ (state.order bidder).quote = quote ∧
    (state.order offerer).instrument = instrument ∧ (state.order offerer).quote = quote ∧
    ∃ bid ask, (state.order bidder).limit = some bid ∧ (state.order offerer).limit = some ask ∧ ask < bid

/-- No protected quotation at another venue is traded through at `price`, unless the
protected market is crossed (Rule 611(b)(4)) or the quotation is being swept. -/
def NoTradeThrough [AddCommGroup K] [Preorder K] (eco : Ecosystem Id Holder Asset K V)
    (state : State Id Holder Asset K) (event : Event Id Holder Asset K) (here : V)
    (instrument quote : Asset) (price : K) : Prop :=
  eco.ProtectedCrossed state instrument quote ∨ ∀ id ∈ state.live, eco.venueOf id ≠ here → eco.protectedAt state id →
    (state.order id).instrument = instrument → (state.order id).quote = quote →
    ∀ limit, (state.order id).limit = some limit →
      (((state.order id).side = .buy → limit ≤ price) ∧
        ((state.order id).side = .sell → price ≤ limit)) ∨ eco.isoSweep state event id

/-- The ecosystem's rule on universal events. -/
def rule [AddCommGroup K] [Preorder K] (eco : Ecosystem Id Holder Asset K V) (state : State Id Holder Asset K) :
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
def toVenue [AddCommGroup K] [Preorder K] (eco : Ecosystem Id Holder Asset K V) : Venue Id Holder Asset K :=
  ⟨eco.rule⟩

variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [LinearOrder K]

/-- Every trade executes inside one venue, under its rulebook. -/
theorem trade_at_one_venue (eco : Ecosystem Id Holder Asset K V)
    {state next : State Id Holder Asset K} {buyer seller : Id} {price quantity : K}
    (step : eco.toVenue.system.step state (.trade buyer seller price quantity) () next) :
    eco.venueOf buyer = eco.venueOf seller ∧
      (eco.rulebook (eco.venueOf buyer)).rule state (.trade buyer seller price quantity) next :=
  ⟨step.2.1, step.2.2.1⟩

/-- **The national best bid and offer bound every execution**, outside a crossed market. -/
theorem trade_within_protected_quotes (eco : Ecosystem Id Holder Asset K V)
    {state next : State Id Holder Asset K} {buyer seller : Id} {price quantity : K}
    (step : eco.toVenue.system.step state (.trade buyer seller price quantity) () next)
    {other : Id} (live : other ∈ state.live) (elsewhere : eco.venueOf other ≠ eco.venueOf buyer)
    (isProtected : eco.protectedAt state other)
    (sameInstrument : (state.order other).instrument = (state.order buyer).instrument)
    (sameQuote : (state.order other).quote = (state.order buyer).quote)
    {limit : K} (limited : (state.order other).limit = some limit)
    (notCrossed : ¬ eco.ProtectedCrossed state (state.order buyer).instrument (state.order buyer).quote)
    (notSwept : ¬ eco.isoSweep state (.trade buyer seller price quantity) other) :
    ((state.order other).side = .buy → limit ≤ price) ∧ ((state.order other).side = .sell → price ≤ limit) :=
  ((step.2.2.2.resolve_left notCrossed) other live elsewhere isProtected sameInstrument sameQuote limit
    limited).resolve_right notSwept

/-- **Trading through requires a sweep or a crossed market.** If a trade goes through a
protected bid or offer resting at another venue, that quotation is being swept by an
intermarket sweep order, or the protected market is crossed. -/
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
    eco.isoSweep state (.trade buyer seller price quantity) other ∨
      eco.ProtectedCrossed state (state.order buyer).instrument (state.order buyer).quote := by
  rcases step.2.2.2 with crossed | protection
  · exact Or.inr crossed
  rcases protection other live elsewhere isProtected sameInstrument sameQuote limit limited with
    ⟨bids, asks⟩ | swept
  · rcases through with ⟨side, lt⟩ | ⟨side, lt⟩
    · exact absurd (bids side) (not_le.mpr lt)
    · exact absurd (asks side) (not_le.mpr lt)
  · exact Or.inl swept

omit [DecidableEq Id] [DecidableEq Asset] in
/-- **Rule 611(b)(4).** While the protected market is crossed, order protection imposes
nothing on a trade, at any venue and any price. -/
theorem crossed_market_lifts_protection (eco : Ecosystem Id Holder Asset K V)
    {state : State Id Holder Asset K} {instrument quote : Asset}
    (crossed : eco.ProtectedCrossed state instrument quote) (event : Event Id Holder Asset K) (here : V)
    (price : K) : eco.NoTradeThrough state event here instrument quote price :=
  Or.inl crossed

/-- **A crossed national market does not freeze the other venues.** While it is crossed,
a trade is an ecosystem step exactly when it is a universal step, both orders rest at one
venue, and that venue's rulebook admits it. -/
theorem crossed_market_trade_allowed (eco : Ecosystem Id Holder Asset K V)
    {state next : State Id Holder Asset K} {buyer seller : Id} {price quantity : K}
    (crossed : eco.ProtectedCrossed state (state.order buyer).instrument (state.order buyer).quote) :
    eco.toVenue.system.step state (.trade buyer seller price quantity) () next ↔
      state.Step (.trade buyer seller price quantity) next ∧ eco.venueOf buyer = eco.venueOf seller ∧
        (eco.rulebook (eco.venueOf buyer)).rule state (.trade buyer seller price quantity) next := by
  constructor
  · intro step
    exact ⟨step.1, step.2.1, step.2.2.1⟩
  · rintro ⟨universalStep, sameVenue, admitted⟩
    exact ⟨universalStep, sameVenue, admitted, Or.inl crossed⟩

end Ecosystem
end MarketMath.Core
