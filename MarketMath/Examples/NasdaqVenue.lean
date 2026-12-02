import MarketMath.Markets.US.Nasdaq.Equity4.CoreVenue
import MarketMath.Examples.NasdaqRefinement

/-! # Witnesses for the Nasdaq continuous venue

1. Under an environment with no short-sale restriction, inapplicable LULD bands and no
   market-wide halt, the crossing bid and offer of `NasdaqRefinement.book` can trade on
   the Nasdaq venue. The trade theorems therefore have models.
2. Under a newly declared Level 1 market-wide halt, the same crossed book admits no
   Nasdaq trade although the universal market admits one. Venue quiescence is strictly
   weaker than universal quiescence, and crossed books can persist on the venue.
-/

namespace MarketMath.Examples.NasdaqVenue

open MarketMath.Core MarketMath.Nasdaq.Equity4 MarketMath.Nasdaq.Equity4.CoreVenue
open MarketMath.Examples.NasdaqRefinement

abbrev Sec := Unit
abbrev Oid := fun _ : Sec => ℕ

def snapshot : Rule4759.SelectedSnapshot :=
  ⟨.nonNight, ∅, fun _ => .undetermined, fun _ => .cqsUqdf, fun _ _ _ => .unobserved⟩

def bookEvidence : BookEvidence Oid :=
  { quotations := fun _ => snapshot
    shortSaleRestriction := fun _ => ⟨False, False, none, 1 / 100⟩
    saleMark := fun _ _ => .longSale
    initialDisplay := fun _ _ => none
    issuerActionView := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ _ => False⟩ }

def luldEvidence : Rule4120.MarketEvidence Oid :=
  { bands := fun _ => .inapplicable
    tradingPauseInForce := fun _ => False
    nasdaqIsPrimaryListingExchange := fun _ => True
    lastSaleEffect := fun _ _ => .updates
    rule611ExceptedOrExempt := fun _ _ => False
    closeOrHaltOrderScope := fun _ _ => .other
    pricedInterestObserved := fun _ _ _ _ => False
    residentTermsObserved := fun _ _ _ => False
    bandLimitedAttempt := fun _ _ _ _ _ => False }

def openControls : Rule4121.Controls ℕ Sec := ⟨none, fun _ => False, [], none⟩

def openEnv : Environment Oid ℕ ℕ ℕ := ⟨fun _ => bookEvidence, fun _ => luldEvidence, fun _ => openControls⟩

theorem nasdaq_continuous_trade_is_possible :
    ∃ next, (continuous openEnv).system.step book (.trade ⟨(), 0⟩ ⟨(), 1⟩ (19 / 2) 3) () next := by
  obtain ⟨next, step⟩ := nasdaq_trade_is_possible
  refine ⟨next, step.1, step.2.1, (), 0, 1, rfl, rfl, Or.inl ⟨?_, ?_, trivial⟩⟩
  · refine ⟨fun needs => absurd needs.1.1 id, fun operates => absurd operates.1 id,
      fun operates => absurd operates.1 id, trivial⟩
  · exact ⟨id, trivial⟩

def level1 : Rule4121.Trigger ℕ :=
  ⟨⟨0, 35100⟩, .one, .ordinary, 5000, 4600, True, True⟩

def haltedEnv : Environment Oid ℕ ℕ ℕ :=
  ⟨fun _ => bookEvidence, fun _ => luldEvidence, fun _ => openControls.newHalt level1⟩

/-- The crossed book is not quiescent in the universal market. -/
theorem crossed_book_not_universally_quiescent : ¬ book.Quiescent := by
  intro quiet
  obtain ⟨next, step⟩ := nasdaq_trade_is_possible
  exact quiet _ _ _ _ next step.1

/-- The same crossed book is quiescent on the Nasdaq venue during a market-wide halt. -/
theorem crossed_book_quiescent_on_halted_venue : VenueQuiescent (continuous haltedEnv) book :=
  halted_market_is_venue_quiescent (prior := openControls) (trigger := level1) rfl

end MarketMath.Examples.NasdaqVenue
