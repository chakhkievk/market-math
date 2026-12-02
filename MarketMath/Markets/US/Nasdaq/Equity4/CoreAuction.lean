import MarketMath.Markets.US.Nasdaq.Equity4.CoreVenue
import MarketMath.Markets.US.Nasdaq.Equity4.AuctionLifecycle
import MarketMath.Core.SinglePrice
import Mathlib.Algebra.Order.Ring.Rat

/-! # Nasdaq crosses on the universal market

A Nasdaq cross (opening, closing, halt/IPO, LULD closing, hybrid closing) is not a new
kind of universal event. It is a run of ordinary universal trades that the venue rule
confines to the fills of a valid `Auction.Run` at its selected price.

The environment adds, for each state and security, the cross in progress (if any).
While a cross is in progress for a security, the only trades admitted in that security
are pieces of the run's fills at the run's selected price. Otherwise the continuous rule
of `CoreVenue` applies (quotes, Reg SHO, LULD, Rule 4121).

Proved:

* every trade during a cross is at the run's selected price and pairs a buy and a sell
  fill leg that Rule 4753 matching accepts (eligibility, limits, pair classes)
  (`cross_trade_is_valid_fill`);
* no continuous-market trade can occur in a security while its cross is in progress
  (`cross_excludes_continuous_trades`);
* the total volume of any cross history is at most the universal demand and the
  universal offer at the selected price (`cross_volume_le_demand_and_offer`). This is
  the core single-price bound, instantiated with no Nasdaq-specific argument;
* every step of the auction venue still projects soundly onto the Rule 4757 book
  (`auction_respects_projection`).

Out of scope here: failed-opening and contingency cancellations, special closing runs,
imbalance publication and the Nasdaq share count `Nat`. Fill shares enter the universal
market as rationals via the cast `Nat → ℚ`.
-/

namespace MarketMath.Nasdaq.Equity4.CoreAuction

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement MarketMath.Nasdaq.Equity4.CoreVenue

universe u v h a d

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable {Day : Type d}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

structure AuctionEnvironment (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a)
    (Day : Type d) extends Environment OrderId Holder Asset Day where
  /-- The cross in progress for a security at a state, if any. -/
  crossIn : CState OrderId Holder Asset → (security : Security) → Option (Auction.Run (OrderId security))

/-- A trade is a piece of a fill of `run` at its selected price. -/
def CrossFill {security : Security} (run : Auction.Run (OrderId security))
    (buyer seller : OrderId security) (price quantity : ℚ) : Prop :=
  run.valid ∧ price = run.selectedPrice ∧
    ∃ fill ∈ run.fills, fill.buyOrder = buyer ∧ fill.sellOrder = seller ∧ quantity ≤ (fill.shares : ℚ)

/-- What a trade in `security` needs, depending on whether a cross is in progress. -/
def PhaseEvidence (env : AuctionEnvironment OrderId Holder Asset Day)
    (before : CState OrderId Holder Asset) (security : Security) (b s : OrderId security)
    (price quantity : ℚ) : Prop :=
  match env.crossIn before security with
  | none => TradeEvidence env.toEnvironment before security b s price quantity ∨
      TradeEvidence env.toEnvironment before security s b price quantity
  | some run => CrossFill run b s price quantity

def rule (env : AuctionEnvironment OrderId Holder Asset Day) (before : CState OrderId Holder Asset) :
    CEvent OrderId Holder Asset → CState OrderId Holder Asset → Prop
  | .trade buyer seller price quantity, _ =>
      ∃ security, ∃ b s : OrderId security, buyer = ⟨security, b⟩ ∧ seller = ⟨security, s⟩ ∧
        PhaseEvidence env before security b s price quantity
  | _, _ => True

/-- Nasdaq with crosses: the universal market restricted by the phase rule. -/
def withCrosses (env : AuctionEnvironment OrderId Holder Asset Day) :
    Venue (Sigma OrderId) Holder Asset ℚ :=
  venue (rule env)

theorem auction_respects_projection (env : AuctionEnvironment OrderId Holder Asset Day) :
    (withCrosses env).system.Respects fun before event _ after =>
      ProjectsCorrectly before event after :=
  venue_respects_projection (rule env)

theorem phase_evidence_of_step {env : AuctionEnvironment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {buyer seller : OrderId security} {price quantity : ℚ}
    (step : (withCrosses env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    PhaseEvidence env before security buyer seller price quantity := by
  obtain ⟨_, _, sec, b, s, hb, hs, evidence⟩ := step
  obtain ⟨rfl, hb'⟩ := Sigma.mk.inj_iff.mp hb
  obtain ⟨-, hs'⟩ := Sigma.mk.inj_iff.mp hs
  have hb'' := eq_of_heq hb'
  have hs'' := eq_of_heq hs'
  subst hb'' hs''
  exact evidence

/-- During a cross every trade is a piece of a valid fill at the selected price. -/
theorem cross_trade_is_valid_fill {env : AuctionEnvironment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {run : Auction.Run (OrderId security)} (crossing : env.crossIn before security = some run)
    {buyer seller : OrderId security} {price quantity : ℚ}
    (step : (withCrosses env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    price = run.selectedPrice ∧
      ∃ fill ∈ run.fills, fill.buyOrder = buyer ∧ fill.sellOrder = seller ∧
        quantity ≤ (fill.shares : ℚ) ∧
        fill.valid run.context.kind run.selectedPrice run.view.interest := by
  have evidence := phase_evidence_of_step step
  unfold PhaseEvidence at evidence
  rw [crossing] at evidence
  obtain ⟨valid, atPrice, fill, mem, buys, sells, room⟩ := evidence
  exact ⟨atPrice, fill, mem, buys, sells, room,
    Auction.every_cross_fill_respects_selected_price_and_pair_classes valid mem⟩

/-- While a cross is in progress for a security, no trade in it can be away from the
selected price. In particular continuous trading in that security is suspended. -/
theorem cross_excludes_continuous_trades {env : AuctionEnvironment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {run : Auction.Run (OrderId security)} (crossing : env.crossIn before security = some run)
    {buyer seller : OrderId security} {price quantity : ℚ} (away : price ≠ run.selectedPrice) :
    ¬ (withCrosses env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after :=
  fun step => away (cross_trade_is_valid_fill crossing step).1

/-- **Cross volume bound on Nasdaq.** Any history of the Nasdaq venue consisting of
trades in `(instrument, quote)` at the selected price of a cross executes at most the
universal demand and offer at that price. -/
theorem cross_volume_le_demand_and_offer (env : AuctionEnvironment OrderId Holder Asset Day)
    {security : Security} (run : Auction.Run (OrderId security))
    {before after : CState OrderId Holder Asset} {labels : List (CEvent OrderId Holder Asset × Unit)}
    {instrument quote : Asset}
    (history : (withCrosses env).system.Executes before labels after) (wf : before.WellFormed)
    (single : ∀ label ∈ labels,
      SinglePriceTrade before.order instrument quote run.selectedPrice label) :
    tradeVolume labels ≤ before.demandAt instrument quote run.selectedPrice ∧
      tradeVolume labels ≤ before.offerAt instrument quote run.selectedPrice :=
  State.venue_single_price_volume_le (withCrosses env) history wf single

end MarketMath.Nasdaq.Equity4.CoreAuction
