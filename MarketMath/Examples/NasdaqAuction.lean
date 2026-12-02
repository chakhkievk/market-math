import MarketMath.Markets.US.Nasdaq.Equity4.CoreAuction
import MarketMath.Examples.Auctions
import Mathlib.Tactic.NormNum

/-! # Witness: a Nasdaq closing cross executed on the universal market

The verified `regularClose` run (one buy and one sell, five shares, selected price 10)
is the cross in progress. Its fill executes as a universal trade on the Nasdaq venue,
and a trade at any other price is excluded. The hypotheses of the cross theorems are
therefore satisfiable.
-/

namespace MarketMath.Examples.NasdaqAuction

open MarketMath.Core MarketMath.Nasdaq.Equity4 MarketMath.Nasdaq.Equity4.CoreVenue
open MarketMath.Nasdaq.Equity4.CoreAuction MarketMath.Examples.Auctions

abbrev Oid := fun _ : Unit => Bool
abbrev Ids := Sigma Oid
abbrev S := State Ids ℕ ℕ ℚ

def buyTerms : Core.Order ℕ ℕ ℚ := ⟨0, 0, 1, .buy, some 10, 5⟩
def sellTerms : Core.Order ℕ ℕ ℚ := ⟨1, 0, 1, .sell, some 10, 5⟩

def closingBook : S :=
  ⟨0, {⟨(), false⟩, ⟨(), true⟩}, fun id => if id.2 then sellTerms else buyTerms, fun _ => 5⟩

def env : AuctionEnvironment Oid ℕ ℕ ℕ :=
  { book := fun _ =>
      { quotations := fun _ => ⟨.nonNight, ∅, fun _ => .undetermined, fun _ => .cqsUqdf,
          fun _ _ _ => .unobserved⟩
        shortSaleRestriction := fun _ => ⟨False, False, none, 1 / 100⟩
        saleMark := fun _ _ => .longSale
        initialDisplay := fun _ _ => none
        issuerActionView := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ _ => False⟩ }
    luld := fun _ =>
      { bands := fun _ => .inapplicable
        tradingPauseInForce := fun _ => False
        nasdaqIsPrimaryListingExchange := fun _ => True
        lastSaleEffect := fun _ _ => .updates
        rule611ExceptedOrExempt := fun _ _ => False
        closeOrHaltOrderScope := fun _ _ => .other
        pricedInterestObserved := fun _ _ _ _ => False
        residentTermsObserved := fun _ _ _ => False
        bandLimitedAttempt := fun _ _ _ _ _ => False }
    controls := fun _ => ⟨none, fun _ => False, [], none⟩
    crossIn := fun _ _ => some regularClose }

theorem closing_cross_executes :
    ∃ next, (withCrosses env).system.step closingBook
      (.trade ⟨(), false⟩ ⟨(), true⟩ 10 5) () next := by
  refine ⟨_, ⟨by simp [closingBook], by simp [closingBook], by decide, ?_, rfl⟩,
    ⟨(), false, true, rfl, rfl⟩, (), false, true, rfl, rfl, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [State.tradeOf], ?_, ?_, ?_, ?_⟩ <;>
      norm_num [State.tradeOf, closingBook, buyTerms, sellTerms, Core.Order.Accepts]
  · refine ⟨ordinary_closing_cross_has_a_fully_evidenced_run, rfl, fiveShareFill,
      List.mem_singleton_self _, rfl, rfl, ?_⟩
    norm_num [fiveShareFill]

theorem closing_cross_excludes_other_prices (price quantity : ℚ) (away : price ≠ 10)
    (next : S) :
    ¬ (withCrosses env).system.step closingBook
      (.trade ⟨(), false⟩ ⟨(), true⟩ price quantity) () next :=
  cross_excludes_continuous_trades (run := regularClose) rfl away

end MarketMath.Examples.NasdaqAuction
