import MarketMath.Markets.US.Nasdaq.Equity4.CoreCrossExecution
import MarketMath.Markets.US.Nasdaq.Equity4.CoreAuctionCancellations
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

open MarketMath.Nasdaq.Equity4.CoreCrossExecution MarketMath.Nasdaq.Equity4.CoreRefinement in
/-- The whole closing cross executes on the universal market, and both orders end with
zero remaining quantity on the projected Rule 4757 book. -/
theorem closing_cross_executes_exactly :
    ∃ after, (withCrosses env).system.Executes closingBook
        (fillLabels () regularClose.selectedPrice regularClose.fills) after ∧
      project after () false = 0 ∧ project after () true = 0 := by
  have exec : Executable closingBook () regularClose :=
    { valid := ordinary_closing_cross_has_a_fully_evidenced_run
      buyLive := by intro fill mem; simp [regularClose, fiveShareFill] at mem; subst mem; simp [closingBook]
      sellLive := by intro fill mem; simp [regularClose, fiveShareFill] at mem; subst mem; simp [closingBook]
      opposes := by intro fill mem; simp [regularClose, fiveShareFill] at mem; subst mem; exact ⟨rfl, rfl, rfl, rfl⟩
      buyAccepts := by
        intro fill mem; simp [regularClose, fiveShareFill] at mem; subst mem
        simp [closingBook, fiveShareFill, buyTerms, Core.Order.Accepts, regularClose]
      sellAccepts := by
        intro fill mem; simp [regularClose, fiveShareFill] at mem; subst mem
        simp [closingBook, fiveShareFill, sellTerms, Core.Order.Accepts, regularClose]
      room := by
        intro order _
        cases order <;> norm_num [regularClose, fiveShareFill, Auction.sharesAllocatedTo,
          Auction.Fill.sharesFor, closingBook] }
  obtain ⟨after, history, debit, _, _⟩ := cross_realises_run_exactly env exec (fun _ _ _ => rfl)
  refine ⟨after, history, ?_, ?_⟩
  · have h := debit false
    have start : project closingBook () false = 5 := by simp [project, closingBook]
    norm_num [regularClose, fiveShareFill, Auction.sharesAllocatedTo, Auction.Fill.sharesFor,
      start] at h
    linarith
  · have h := debit true
    have start : project closingBook () true = 5 := by simp [project, closingBook]
    norm_num [regularClose, fiveShareFill, Auction.sharesAllocatedTo, Auction.Fill.sharesFor,
      start] at h
    linarith

end MarketMath.Examples.NasdaqAuction

namespace MarketMath.Examples.NasdaqAuction

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement
open MarketMath.Nasdaq.Equity4.CoreAuctionCancellations

/-- A scoped cancellation of the buy interest executes and zeroes exactly that order:
the sell order keeps its five shares. -/
theorem scoped_cancellation_zeroes_only_the_scope :
    ∃ after, (MarketMath.Nasdaq.Equity4.CoreAuction.withCrosses env).system.Executes closingBook
        (cancelLabels () [false]) after ∧
      project after () false = 0 ∧ project after () true = 5 := by
  obtain ⟨after, history, zeroed, kept, _⟩ :=
    scoped_cancellation_realised env (security := ()) (fun order => order = false) closingBook [false] (by simp)
      (by intro order; cases order <;> simp [closingBook])
  refine ⟨after, history, zeroed false rfl, ?_⟩
  rw [kept true (by decide)]
  simp [project, closingBook]

end MarketMath.Examples.NasdaqAuction
