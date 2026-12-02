import MarketMath.Examples.Routing

namespace MarketMath.Examples.TradingUnits

open Nasdaq.Equity4 Nasdaq.Equity7 US.RegNMS

theorem literal_round_lot_boundaries_and_gap :
    lotFromAverage 250 = some .shares100 ∧
      lotFromAverage (25001 / 100) = some .shares40 ∧
      lotFromAverage (50001 / 200) = none ∧
      lotFromAverage (100001 / 100) = some .shares10 ∧
      lotFromAverage (1000001 / 100) = some .share1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem forty_share_lot_reports_two_hundred_forty_out_of_two_hundred_fifty :
    roundedDownToLot (40 : Nat) 250 240 :=
  display_quotient_rounds_down .shares40 250

theorem old_and_amended_tick_schedules_at_one_dollar :
    TickSchedule.increment .beforeAmendment 1 = 1 / 100 ∧
      TickSchedule.increment (.amendedMeasured (15 / 1000)) 1 = 5 / 1000 ∧
      TickSchedule.increment .amendedNewNMSStock 1 = 1 / 100 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

def executionAgainstHalfDollarQuote : AccessFeeCharge where
  protectedOrRelevantSROBest := True
  againstNMSStockQuoteOfThisTradingCenter := True
  quotePrice := 1 / 2
  sharesExecutedAgainstQuote := 100
  chargedAccessFees := 15 / 100

theorem one_hundred_half_dollar_shares_at_old_cap_but_above_amended_cap :
    executionAgainstHalfDollarQuote.clears610c .beforeAmendment False ∧
      ¬ executionAgainstHalfDollarQuote.clears610c .amended False := by
  constructor
  · intro _ _
    change (15 / 100 : Rat) ≤ 100 * FeeCapSchedule.capPerShare .beforeAmendment (1 / 2)
    rw [access_fee_uses_proportional_cap_below_one_dollar (by decide +kernel : (1 / 2 : Rat) < 1)]
    decide +kernel
  · refine above_cap_cannot_clear_fee_rule ⟨trivial, trivial⟩ (fun no => no) ?_
    change (100 : Rat) * FeeCapSchedule.capPerShare .amended (1 / 2) < 15 / 100
    rw [access_fee_uses_proportional_cap_below_one_dollar (by decide +kernel : (1 / 2 : Rat) < 1)]
    decide +kernel

def thresholdDay : OpeningFeeFacts where
  feeClass := .limitOnOpen
  executedShares := 1000
  priorMonthAddedAverageDailyShares := 1000000
  greatestEarlierDayFeeTotal := 34999

theorem crossing_opening_fee_threshold_keeps_full_fee_for_that_day :
    thresholdDay.fee = 3 / 2 ∧
      35000 < thresholdDay.greatestEarlierDayFeeTotal + thresholdDay.fee ∧
      ({ thresholdDay with greatestEarlierDayFeeTotal := 70001 / 2 } : OpeningFeeFacts).fee = 0 := by
  have below : thresholdDay.greatestEarlierDayFeeTotal < 35000 := by decide +kernel
  have full : thresholdDay.fee = 3 / 2 := by
    rw [opening_fee_is_full_before_prior_day_threshold below]
    decide +kernel
  refine ⟨full, ?_, opening_fee_is_zero_after_threshold_day ⟨?_, ?_⟩⟩
  · rw [full]
    decide +kernel
  · decide +kernel
  · decide +kernel

end MarketMath.Examples.TradingUnits
