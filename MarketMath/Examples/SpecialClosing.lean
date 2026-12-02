import MarketMath.Examples.Auctions

namespace MarketMath.Examples.SpecialClosing

open Nasdaq.Equity4.Auction Nasdaq.Equity4.ClosingContingency
open US.Regulation.LULD

def planLimitEpisode : LimitEpisode :=
  ⟨56985, ⟨9, 11, some 11, some 12⟩, .up, none⟩

def planLatePause : Pause :=
  ⟨⟨34200, 57600⟩, .limitExpiry planLimitEpisode, 57000, .certifiedInForceThrough 57599, True, True⟩

def luldClosingEvidence : LULDClosingEvidence :=
  ⟨True, True, planLatePause, 57000, False, .up, none, none, ⟨9, 11⟩, ⟨9, 11⟩,
    1, 1 / 100, 1 / 100, True⟩

theorem limit_expiry_at_final_window_boundary_admits_luld_closing :
    luldClosingEvidence.admitted := by
  refine ⟨trivial, trivial, ⟨trivial, trivial, ?_⟩, rfl, ?_, ?_, ⟨rfl, rfl, rfl⟩, trivial, ?_⟩
  · refine ⟨⟨by decide +kernel, rfl, ?_⟩, ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, ?_⟩
    · intro offer same
      have known : some (12 : Rat) = some offer := same
      obtain rfl := Option.some.inj known
      decide +kernel
    · rintro ⟨_, impossible, _, _⟩
      cases impossible
  · refine ⟨le_rfl, ?_⟩
    change (57000 : Rat) ≤ 57599
    decide +kernel
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · decide +kernel

theorem luld_pause_without_auction_allows_other_centers_at_1605 :
    latePauseAllowsSuccessorTrading planLatePause (.certifiedAbsentThrough 57900) 57900 := by
  exact ⟨luld_cross_admission_requires_plan_closing_attempt
    limit_expiry_at_final_window_boundary_admits_luld_closing,
    by decide +kernel, by decide +kernel⟩

def hybridContext : SpecialClosingContext :=
  .hybrid ⟨True, .subparagraphB1Bi, True, 57300, 57200, 57300, 10, ⟨9, 11⟩,
    1 / 20, 1 / 100, True⟩

theorem qualifying_late_loc_can_follow_noii_at_same_timestamp :
    hybridContext.allowsLateLOC ⟨57300, 57300, True, some 10, none⟩ := by
  refine ⟨⟨le_rfl, le_rfl, trivial, by decide +kernel⟩, ?_⟩
  change (57000 : Rat) < 57200
  decide +kernel

def emptyCandidateView : PriceView where
  considered := ∅
  executable _ := 0
  unmatchedCriterion _ := 0
  enteredPriceWithResidual _ := False
  distanceReference := none

theorem hybrid_buy_imbalance_uses_actual_threshold_endpoint :
    hybridContext.admitted ∧ hybridContext.bounds ⟨8, 12⟩ ∧
      hybridContext.selects ⟨8, 12⟩ emptyCandidateView Set.univ .buy 12 := by
  refine ⟨?_, ?_, ⟨by decide +kernel, le_rfl⟩, Or.inr ⟨?_, rfl⟩⟩
  · exact ⟨trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel⟩, trivial, by decide +kernel⟩
  · refine ⟨by decide +kernel, ?_⟩
    change (8 : Rat) ≤ 12
    decide +kernel
  · intro price survives
    exact survives.1.1.1.1

def contingencyExample : PriceInputs Bool where
  session := ⟨34200, 57600⟩
  updates := [
    ⟨false, 57550, some ⟨57550, 1, 100, 10, true⟩⟩,
    ⟨true, 57600, some ⟨57600, 2, 200, 12, true⟩⟩,
    ⟨true, 57605, some ⟨57600, 2, 200, 16, true⟩⟩,
    ⟨true, 57611, none⟩]
  calculatedAt := 57610
  completeNormalizedTapeThroughCalculation := True
  alternateExchangeClose := .observed 11
  priorNOCP := .observed 9

def documentedDisruption (decisionAt : Rat) : Decision :=
  ⟨decisionAt, .president, True, True, True, True⟩

theorem contingency_vwap_includes_corrected_closing_trade_before_cutoff :
    contingencyExample.reportableSource (documentedDisruption 54001) (.consolidatedVWAP 14) := by
  refine ⟨⟨trivial, trivial, fun _ => trivial, trivial⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, trivial, by decide +kernel⟩

theorem contingency_prioritizes_alternate_close_at_exact_cutoff :
    contingencyExample.reportableSource (documentedDisruption 54000) (.alternateExchange 11) := by
  refine ⟨⟨trivial, trivial, fun _ => trivial, trivial⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, trivial, by decide +kernel⟩

end MarketMath.Examples.SpecialClosing
