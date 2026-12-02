import MarketMath.Examples.VolatilityBook

namespace MarketMath.Examples.CircuitBreakerBook

open Nasdaq.Equity4 Nasdaq.Equity4.Rule4121 Nasdaq.Equity4.Auction
open Examples.Auctions

def regularLevelOne : Trigger Nat := ⟨⟨5, 55500⟩, .one, .ordinary, 100, 93, True, True⟩

theorem level_one_at_exact_1525_and_seven_percent_is_valid : regularLevelOne.valid := by
  exact ⟨trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel, le_rfl⟩

def earlyLevelTwo : Trigger Nat := ⟨⟨5, 44700⟩, .two, .scheduled1300Close, 100, 87, True, True⟩

theorem level_two_at_exact_1225_on_early_close_is_valid : earlyLevelTwo.valid := by
  exact ⟨trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel, le_rfl⟩

def fridayLevelThree : Trigger Nat := ⟨⟨5, 57599⟩, .three, .ordinary, 100, 80, True, True⟩

def sampleCalendar : SessionCalendar Nat := ⟨fun day => day = 5 ∨ day = 8, fun _ => .ordinary⟩

theorem friday_level_three_can_lift_at_four_on_monday :
    fridayLevelThree.valid ∧ levelThreeCanLift sampleCalendar fridayLevelThree ⟨8, 14400⟩ := by
  refine ⟨⟨trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    rfl, 8, ?_, Or.inr ⟨rfl, le_rfl⟩⟩
  refine ⟨by decide, Or.inr rfl, ?_⟩
  rintro day later (friday | monday)
  · subst day
    exact (Nat.lt_irrefl _ later).elim
  · subst day
    exact le_rfl

def restoringBasis : CollarBasis := ⟨10, 1 / 100, 1 / 2, True⟩

def clearAtTen : Preview := ⟨some 10, 0, 0⟩

def monitorAtEnd (round : DisplayRound) : Monitoring :=
  ⟨fun time => if time = round.endsAt then some clearAtTen else none, fun _ => True, fun _ _ => False⟩

def clockAtReopen : MarketInstant Nat := ⟨5, 56400⟩

def initialReopenDisplay : DisplayEvidence :=
  ⟨[], True, .observed 10, restoringBasis, monitorAtEnd,
    DisplayRound.first regularLevelOne.atTime.secondET restoringBasis, clearAtTen⟩

theorem initial_display_releases_at_exact_fifteen_minutes :
    initialReopenDisplay.permits regularLevelOne clockAtReopen := by
  refine ⟨Or.inl rfl, rfl, ⟨trivial, Or.inr ⟨?_, rfl⟩⟩, .started ?_,
    ?_, ?_, Or.inl ⟨by decide, by decide +kernel⟩, ?_⟩
  · intro _ empty
    cases empty
  · refine ⟨by decide +kernel, by decide +kernel, trivial, Or.inr ⟨by decide +kernel, ?_⟩⟩
    have same : (10 : Rat) / 20 = 1 / 2 := by decide +kernel
    change roundsToNearestIncrement (1 / 100) (10 / 20) (1 / 2)
    rw [same]
    exact exact_grid_offset_is_nearest_increment (by decide +kernel) ⟨50, by decide +kernel⟩
  · change (if (56400 : Rat) = 55500 + 900 then some clearAtTen else none) = some clearAtTen
    have endOfWindow : (56400 : Rat) = 55500 + 900 := by decide +kernel
    simp [endOfWindow]
  · rintro (lower | upper)
    · rcases lower with ⟨price, found, tooLow⟩ | unfilled
      · have atTen : price = 10 := (Option.some.inj found).symm
        subst price
        exact (by decide +kernel : ¬ (10 : Rat) < 10 - 1 / 2) tooLow
      · exact Nat.lt_irrefl _ unfilled
    · rcases upper with ⟨price, found, tooHigh⟩ | unfilled
      · have atTen : price = 10 := (Option.some.inj found).symm
        subst price
        exact (by decide +kernel : ¬ (10 : Rat) + 1 / 2 < 10) tooHigh
      · exact Nat.lt_irrefl _ unfilled
  · intro impossible
    exact ((by decide : ¬ 2 ≤ 0) impossible).elim

def haltRunAtTen : Run Bool :=
  { regularClose with context := .halt (.alreadyTraded 10), interestCountedForPriceTie := [false, true] }

theorem reopening_run_matches_five_shares_at_ten : haltRunAtTen.valid := by
  have best := two_eligible_orders_attain_five_share_maximum_for_cross .halt
  have onlyCandidate {price : Rat} (h : price ∈ uniquePrice.considered) : price = 10 := h
  have choice : uniquePrice.standardSelects 10 :=
    ⟨⟨⟨⟨rfl, fun _ _ => le_rfl⟩, fun _ _ => le_rfl⟩,
      Or.inl (fun _ inTier => onlyCandidate inTier.1.1)⟩,
      Or.inl (fun _ inTier => onlyCandidate inTier.1.1.1)⟩
  refine ⟨?_, ⟨?_, ?_⟩, ⟨rfl, choice, rfl⟩, trivial, best, Or.inl ⟨?_, rfl⟩, best, by decide⟩
  · intro price considered
    obtain rfl := onlyCandidate considered
    exact ⟨[fiveShareFill], best, rfl⟩
  · refine ⟨by decide, ?_⟩
    intro order
    constructor
    · intro _
      exact ⟨show 0 < (5 : Nat) from by decide, trivial, trivial⟩
    · intro _
      cases order <;> decide
  · intro price considered
    obtain rfl := onlyCandidate considered
    exact ⟨[fiveShareFill], best, by decide, fun _ _ => Nat.zero_le _⟩
  · rintro ⟨order, empty, _⟩
    exact empty

def beforeCross : Rule4120.BookState WitnessOrder :=
  ⟨closeBookBefore, fun _ _ => some ⟨10, 1⟩⟩

def afterCross : Rule4120.BookState WitnessOrder :=
  ⟨closeBookAfter, fun _ _ => none⟩

def auctionCore : OpenSystem (Rule4120.BookState WitnessOrder) (MarketInstant Nat) (Rule4120.Action WitnessOrder) :=
  Rule4120.withVolatilityBookRules ⟨fun _ _ _ _ => True⟩ ⟨fun _ _ _ _ => True⟩
    ⟨fun _ _ _ _ => False⟩ (fun _ _ => VolatilityBook.ordinaryUnits) (fun _ _ => VolatilityBook.closingBandEvidence)

theorem reopening_debits_the_volatility_book_through_halt_cross :
    auctionCore.step beforeCross clockAtReopen (.core (.cross (security := ()) haltRunAtTen)) afterCross := by
  refine ⟨trivial, ⟨trivial, reopening_run_matches_five_shares_at_ten, rfl, ?_, ?_⟩, ?_⟩
  · intro order
    cases order <;> decide
  · intro security _ other
    cases security
    exact (other rfl).elim
  · intro _
    have ordered : (9 : Rat) ≤ 11 := by decide +kernel
    exact ⟨id, ordered, Or.inl ⟨by decide +kernel, by decide +kernel⟩⟩

def noHalt : Controls Nat Unit := ⟨none, fun _ => False, [], none⟩

def beforeHalt : Book Nat WitnessOrder := ⟨noHalt, beforeCross⟩

def marketHalted : Book Nat WitnessOrder :=
  ⟨noHalt.newHalt regularLevelOne, beforeCross⟩

def marketReopened : Book Nat WitnessOrder :=
  ⟨marketHalted.controls.releaseSecurity clockAtReopen (), afterCross⟩

def venueFacts : VenueEvidence WitnessOrder :=
  ⟨fun _ => True, fun _ => False, fun _ _ => False, fun _ _ _ => False, fun _ => False, True⟩

def market : OpenSystem (Book Nat WitnessOrder) (MarketInstant Nat) (Action Nat WitnessOrder) :=
  withMarketWideCircuitBreakers ⟨fun _ _ _ _ => True⟩ auctionCore sampleCalendar id (fun _ _ => venueFacts)

theorem clocked_market_halts_then_reopens_on_same_five_share_allocation :
    market.step beforeHalt regularLevelOne.atTime (.declare regularLevelOne) marketHalted ∧
      market.step marketHalted clockAtReopen (.reopenNasdaqCross (security := ()) initialReopenDisplay haltRunAtTen)
        marketReopened ∧ marketReopened.controls.allowsTrading () := by
  refine ⟨?_, ?_, by exact ⟨by decide, Or.inl rfl⟩⟩
  · refine ⟨trivial, ?_, level_one_at_exact_1525_and_seven_percent_is_valid, rfl,
      Or.inl rfl, rfl, by decide, ?_, rfl, rfl⟩
    · intro _ impossible
      cases impossible
    · intro _ impossible
      cases impossible
  · refine ⟨trivial, ?_, regularLevelOne, rfl, id, trivial, id, initial_display_releases_at_exact_fifteen_minutes,
      ⟨rfl, rfl, fun _ impossible => impossible.elim⟩, reopening_debits_the_volatility_book_through_halt_cross, rfl⟩
    intro last stored
    have prior : some regularLevelOne.atTime = some last := stored
    obtain rfl := Option.some.inj prior
    exact Or.inr ⟨rfl, by decide +kernel⟩

end MarketMath.Examples.CircuitBreakerBook
