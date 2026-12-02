import MarketMath.Markets.US.Nasdaq.Equity4.CoreAuction
import MarketMath.Markets.US.Nasdaq.Equity4.SpecialClosingCross

/-! # Special closing runs on the universal market

Besides ordinary crosses, Nasdaq conducts special closing runs, for example the LULD
Closing Cross or the hybrid close, under `SpecialClosingCross`. They have their own price
selection inside a band and their own execution view. The environment adds the special
run in progress for each security. While one is in progress, the only trades admitted
in that security are pieces of its fills at its selected price. Otherwise the ordinary
cross and continuous rules of `CoreAuction` apply.

Proved:

* `special_trade_is_valid_fill`: every trade during a special run is at the run's
  selected price and pairs the legs of a fill that the run's execution view accepts;
* `special_trade_within_band`: that price is inside the special-close band;
* `special_excludes_other_prices`: no trade in the security at any other price;
* `special_respects_projection`: steps still project to allowed Rule 4757 book steps.
-/

namespace MarketMath.Nasdaq.Equity4.CoreSpecialClose

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement MarketMath.Nasdaq.Equity4.CoreVenue
open MarketMath.Nasdaq.Equity4.CoreAuction MarketMath.Nasdaq.Equity4.Auction

universe u v h a d

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable {Day : Type d}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

structure SpecialEnvironment (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a)
    (Day : Type d) extends AuctionEnvironment OrderId Holder Asset Day where
  /-- The special closing run in progress for a security at a state, if any. -/
  specialIn : CState OrderId Holder Asset → (security : Security) →
    Option (SpecialCloseRun (OrderId security))

/-- A trade is a piece of a fill of the special run at its selected price. -/
def SpecialFill {security : Security} (run : SpecialCloseRun (OrderId security))
    (buyer seller : OrderId security) (price quantity : ℚ) : Prop :=
  run.valid ∧ price = run.selectedPrice ∧
    ∃ fill ∈ run.fills, fill.buyOrder = buyer ∧ fill.sellOrder = seller ∧ quantity ≤ (fill.shares : ℚ)

def rule (env : SpecialEnvironment OrderId Holder Asset Day) (before : CState OrderId Holder Asset) :
    CEvent OrderId Holder Asset → CState OrderId Holder Asset → Prop
  | .trade buyer seller price quantity, _ =>
      ∃ security, ∃ b s : OrderId security, buyer = ⟨security, b⟩ ∧ seller = ⟨security, s⟩ ∧
        match env.specialIn before security with
        | some run => SpecialFill run b s price quantity
        | none => PhaseEvidence env.toAuctionEnvironment before security b s price quantity
  | _, _ => True

/-- Nasdaq with ordinary crosses and special closing runs. -/
def withSpecialClose (env : SpecialEnvironment OrderId Holder Asset Day) :
    Venue (Sigma OrderId) Holder Asset ℚ :=
  venue (rule env)

theorem special_respects_projection (env : SpecialEnvironment OrderId Holder Asset Day) :
    (withSpecialClose env).system.Respects fun before event _ after =>
      ProjectsCorrectly before event after :=
  venue_respects_projection (rule env)

theorem special_evidence {env : SpecialEnvironment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {run : SpecialCloseRun (OrderId security)} (special : env.specialIn before security = some run)
    {buyer seller : OrderId security} {price quantity : ℚ}
    (step : (withSpecialClose env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    SpecialFill run buyer seller price quantity := by
  obtain ⟨_, _, sec, b, s, hb, hs, evidence⟩ := step
  obtain ⟨rfl, hb'⟩ := Sigma.mk.inj_iff.mp hb
  obtain ⟨-, hs'⟩ := Sigma.mk.inj_iff.mp hs
  have hb'' := eq_of_heq hb'
  have hs'' := eq_of_heq hs'
  subst hb'' hs''
  simp only [special] at evidence
  exact evidence

/-- Every trade during a special run is a piece of an accepted fill at the selected price. -/
theorem special_trade_is_valid_fill {env : SpecialEnvironment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {run : SpecialCloseRun (OrderId security)} (special : env.specialIn before security = some run)
    {buyer seller : OrderId security} {price quantity : ℚ}
    (step : (withSpecialClose env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    price = run.selectedPrice ∧
      ∃ fill ∈ run.fills, fill.buyOrder = buyer ∧ fill.sellOrder = seller ∧
        quantity ≤ (fill.shares : ℚ) ∧
        fill.valid run.context.cross run.selectedPrice run.forActualExecution.interest := by
  obtain ⟨valid, atPrice, fill, mem, buys, sells, room⟩ := special_evidence special step
  exact ⟨atPrice, fill, mem, buys, sells, room, valid.2.2.2.2.2.2.2.1.1.1 fill mem⟩

/-- The special-close price is inside the band. -/
theorem special_trade_within_band {env : SpecialEnvironment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {run : SpecialCloseRun (OrderId security)} (special : env.specialIn before security = some run)
    {buyer seller : OrderId security} {price quantity : ℚ}
    (step : (withSpecialClose env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after) :
    run.band.contains price := by
  obtain ⟨valid, atPrice, _⟩ := special_evidence special step
  rw [atPrice]
  exact special_close_selected_price_stays_within_band valid.2.2.2.2.2.2.1

theorem special_excludes_other_prices {env : SpecialEnvironment OrderId Holder Asset Day}
    {before after : CState OrderId Holder Asset} {security : Security}
    {run : SpecialCloseRun (OrderId security)} (special : env.specialIn before security = some run)
    {buyer seller : OrderId security} {price quantity : ℚ} (away : price ≠ run.selectedPrice) :
    ¬ (withSpecialClose env).system.step before
      (.trade ⟨security, buyer⟩ ⟨security, seller⟩ price quantity) () after :=
  fun step => away (special_trade_is_valid_fill special step).1

end MarketMath.Nasdaq.Equity4.CoreSpecialClose
