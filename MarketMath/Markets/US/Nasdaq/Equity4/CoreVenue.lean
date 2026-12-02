import MarketMath.Markets.US.Nasdaq.Equity4.CoreRefinement
import MarketMath.Markets.US.Nasdaq.Equity4.ObservedBook
import MarketMath.Markets.US.Nasdaq.Equity4.CircuitBreakerBook

/-! # The Nasdaq continuous market as a restriction of the universal market

This file gathers the venue-level evidence of several Nasdaq and national rules into
the `extra` condition of the Nasdaq `Core.Venue`:

* Rule 4759 / 4763 / Rule 4757 observed-book evidence (`BookEvidence`): quote-source
  selection, the Regulation SHO short-sale price gate, Supplemental NBBO binding;
* Rule 4120 / LULD band evidence (`Rule4120.MarketEvidence.executionClears`): no trading
  pause and the price inside the effective bands unless exempt;
* Rule 4121 market-wide circuit-breaker controls (`Rule4121.Controls.allowsTrading`).

The evidence is an *environment*: an external input of the open system. It is a
function of the market state but nothing is assumed about how it is produced. Feed
decoders, processors and clocks are the modules that justify a particular environment.

Results:

* every trade on the Nasdaq continuous venue is, on the projected Rule 4757 book, an
  `execute` step that also satisfies the observed-book evidence
  (`continuous_trade_is_observed_book_step`);
* every such trade clears LULD and occurs only while the circuit-breaker controls allow
  trading in that security (`continuous_trade_clears_luld`,
  `continuous_trade_allowed_by_controls`);
* a newly declared market-wide halt stops all trading, whatever the book
  (`no_trade_after_new_market_halt`). Crossed books can therefore persist on Nasdaq.
  Universal quiescence implies venue quiescence, but not the converse
  (`universal_quiescent_implies_venue_quiescent`, and the witness in
  `Examples/NasdaqVenue`). Locked and crossed states are an emergent consequence of
  the venue rules, not of the universal market.

Scope boundary: auctions, reserve refresh, Minimum Quantity, routing and
issuer-action mass cancellation keep their own action types. They are not yet events
of this venue (see `ROADMAP.md`).
-/

namespace MarketMath.Nasdaq.Equity4.CoreVenue

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement Rule4757

universe u v h a d

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable {Day : Type d}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

abbrev CState (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a) :=
  State (Sigma OrderId) Holder Asset ℚ

abbrev CEvent (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a) :=
  Core.Event (Sigma OrderId) Holder Asset ℚ

/-- External evidence available to the venue at each state. -/
structure Environment (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a)
    (Day : Type d) where
  book : CState OrderId Holder Asset → BookEvidence OrderId
  luld : CState OrderId Holder Asset → Rule4120.MarketEvidence OrderId
  controls : CState OrderId Holder Asset → Rule4121.Controls Day Security

/-- The Nasdaq condition on a continuous-market trade between orders `incoming` and
`resting` of one security, at `price` for `quantity`. -/
def TradeEvidence (env : Environment OrderId Holder Asset Day) (before : CState OrderId Holder Asset)
    (security : Security) (incoming resting : OrderId security) (price quantity : ℚ) : Prop :=
  (env.book before).agreesWithAction
      (BookAction.execute (Quantity := Qty (Security := Security)) incoming resting quantity price none) ∧
    (env.luld before).executionClears security none price ∧
    (env.controls before).allowsTrading security

/-- The venue rule. A trade needs one incoming/resting orientation of its two legs for
which the evidence holds. Other events are unrestricted here. -/
def rule (env : Environment OrderId Holder Asset Day) (before : CState OrderId Holder Asset) :
    CEvent OrderId Holder Asset → CState OrderId Holder Asset → Prop
  | .trade buyer seller price quantity, _ =>
      ∃ security, ∃ b s : OrderId security, buyer = ⟨security, b⟩ ∧ seller = ⟨security, s⟩ ∧
        (TradeEvidence env before security b s price quantity ∨
          TradeEvidence env before security s b price quantity)
  | _, _ => True

/-- The Nasdaq continuous venue. -/
def continuous (env : Environment OrderId Holder Asset Day) : Venue (Sigma OrderId) Holder Asset ℚ :=
  venue (rule env)

/-- Steps of the continuous venue are steps of the refinement venue, so all projection
results of `CoreRefinement` apply. -/
theorem continuous_respects_projection (env : Environment OrderId Holder Asset Day) :
    (continuous env).system.Respects fun before event _ after =>
      ProjectsCorrectly before event after :=
  venue_respects_projection (rule env)

theorem continuous_trade_is_observed_book_step {env : Environment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {buyer seller : OrderId security} {price quantity : ℚ}
    (step : (continuous env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    ∃ incoming resting : OrderId security,
      ((incoming = buyer ∧ resting = seller) ∨ (incoming = seller ∧ resting = buyer)) ∧
      bookRule (project before) (project after) (.execute incoming resting quantity price none) ∧
      (env.book before).agreesWithAction
        (BookAction.execute (Quantity := Qty (Security := Security)) incoming resting quantity price
          none) := by
  obtain ⟨core, _, sec, b, s, hb, hs, evidence⟩ := step
  obtain ⟨rfl, hb'⟩ := Sigma.mk.inj_iff.mp hb
  obtain ⟨-, hs'⟩ := Sigma.mk.inj_iff.mp hs
  have hb'' := eq_of_heq hb'
  have hs'' := eq_of_heq hs'
  subst hb'' hs''
  rcases evidence with ev | ev
  · exact ⟨buyer, seller, Or.inl ⟨rfl, rfl⟩,
      trade_projects_to_execute core (Or.inl ⟨rfl, rfl⟩), ev.1⟩
  · exact ⟨seller, buyer, Or.inr ⟨rfl, rfl⟩,
      trade_projects_to_execute core (Or.inr ⟨rfl, rfl⟩), ev.1⟩

/-- Extract the common LULD and control conditions from either orientation. -/
theorem trade_conditions {env : Environment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {buyer seller : Sigma OrderId} {price quantity : ℚ}
    (step : (continuous env).system.step before (.trade buyer seller price quantity) () after) :
    ∃ security, ∃ b s : OrderId security, buyer = ⟨security, b⟩ ∧ seller = ⟨security, s⟩ ∧
      (env.luld before).executionClears security none price ∧
      (env.controls before).allowsTrading security := by
  obtain ⟨_, _, security, b, s, hb, hs, evidence⟩ := step
  rcases evidence with ev | ev
  · exact ⟨security, b, s, hb, hs, ev.2.1, ev.2.2⟩
  · exact ⟨security, b, s, hb, hs, ev.2.1, ev.2.2⟩

theorem continuous_trade_clears_luld {env : Environment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {buyer seller : OrderId security} {price quantity : ℚ}
    (step : (continuous env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    (env.luld before).executionClears security none price := by
  obtain ⟨sec, b, s, hb, _, clears, _⟩ := trade_conditions step
  obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp hb
  exact clears

theorem continuous_trade_allowed_by_controls {env : Environment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {buyer seller : OrderId security} {price quantity : ℚ}
    (step : (continuous env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    (env.controls before).allowsTrading security := by
  obtain ⟨sec, b, s, hb, _, _, allowed⟩ := trade_conditions step
  obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp hb
  exact allowed

/-- With effective LULD bands and no single-price auction, a continuous trade either
executes inside the bands or carries exemption evidence. -/
theorem continuous_trade_within_bands_or_exempt {env : Environment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {buyer seller : OrderId security} {price quantity : ℚ} {bands : US.Regulation.LULD.Bands}
    (effective : (env.luld before).bands security = .effective bands)
    (step : (continuous env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    bands.contains price ∨
      (⟨none, (env.luld before).nasdaqIsPrimaryListingExchange security,
        (env.luld before).lastSaleEffect security price,
        (env.luld before).rule611ExceptedOrExempt security price⟩ :
          US.Regulation.LULD.TradeExclusionEvidence).exempt := by
  have clears := (continuous_trade_clears_luld step).2
  rw [effective] at clears
  exact clears.2

/-- A market-wide halt declared at `before` blocks every trade from `before`. -/
theorem no_trade_after_new_market_halt {env : Environment OrderId Holder Asset Day}
    {before : CState OrderId Holder Asset} {prior : Rule4121.Controls Day Security}
    {trigger : Rule4121.Trigger Day} (halted : env.controls before = prior.newHalt trigger)
    (buyer seller : Sigma OrderId) (price quantity : ℚ) (after : CState OrderId Holder Asset) :
    ¬ (continuous env).system.step before (.trade buyer seller price quantity) () after := by
  intro step
  obtain ⟨security, _, _, _, _, _, allowed⟩ := trade_conditions step
  rw [halted] at allowed
  exact Rule4121.newly_declared_market_halt_blocks_every_stock prior trigger security allowed

/-- No trade is possible on the venue. -/
def VenueQuiescent (venue : Venue (Sigma OrderId) Holder Asset ℚ)
    (state : CState OrderId Holder Asset) : Prop :=
  ∀ buyer seller price quantity next,
    ¬ venue.system.step state (.trade buyer seller price quantity) () next

theorem universal_quiescent_implies_venue_quiescent (venue : Venue (Sigma OrderId) Holder Asset ℚ)
    {state : CState OrderId Holder Asset} (quiet : state.Quiescent) : VenueQuiescent venue state :=
  fun buyer seller price quantity next step => quiet buyer seller price quantity next step.1

theorem halted_market_is_venue_quiescent {env : Environment OrderId Holder Asset Day}
    {state : CState OrderId Holder Asset} {prior : Rule4121.Controls Day Security}
    {trigger : Rule4121.Trigger Day} (halted : env.controls state = prior.newHalt trigger) :
    VenueQuiescent (continuous env) state :=
  no_trade_after_new_market_halt halted

end MarketMath.Nasdaq.Equity4.CoreVenue
