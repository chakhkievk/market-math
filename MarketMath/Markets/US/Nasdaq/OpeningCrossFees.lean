import MarketMath.Markets.US.Regulation.QuoteAccess

/-! Nasdaq Equity 7 §118(e)(1), post-February 2, 2026 interpretation.
The waiver depends on whether the month-to-date total crossed its threshold
on any earlier trading day in the month. -/

namespace MarketMath.Nasdaq.Equity7

open US.RegNMS

inductive OpeningOrderFeeClass
  | marketOnOpen | limitOnOpen | goodTillCanceled | immediateOrCancel | other

def OpeningOrderFeeClass.perShare : OpeningOrderFeeClass → Rat
  | .marketOnOpen | .limitOnOpen | .goodTillCanceled | .immediateOrCancel => 15 / 10000
  | .other => 11 / 10000

structure OpeningFeeFacts where
  feeClass : OpeningOrderFeeClass
  executedShares : Nat
  priorMonthAddedAverageDailyShares : Rat
  greatestEarlierDayFeeTotal : Rat

/-- The ledger adapter supplies the totals through each earlier trading day
of this month. Zero can serve as the initial running maximum. -/
def OpeningFeeFacts.bindsEarlierTotals (facts : OpeningFeeFacts) (earlierTotals : Set Rat) : Prop :=
  (∀ total ∈ earlierTotals, total ≤ facts.greatestEarlierDayFeeTotal) ∧
    (facts.greatestEarlierDayFeeTotal = 0 ∨ facts.greatestEarlierDayFeeTotal ∈ earlierTotals)

def OpeningFeeFacts.thresholdWaivesFee (facts : OpeningFeeFacts) : Prop :=
  1000000 ≤ facts.priorMonthAddedAverageDailyShares ∧
    35000 ≤ facts.greatestEarlierDayFeeTotal

instance (facts : OpeningFeeFacts) : Decidable facts.thresholdWaivesFee := by
  unfold OpeningFeeFacts.thresholdWaivesFee
  infer_instance

/-- In-scope Opening Cross executions in securities priced at or above $1.
The earlier-day view excludes every execution from the current trading day. -/
def OpeningFeeFacts.fee (facts : OpeningFeeFacts) : Rat :=
  if facts.thresholdWaivesFee then 0 else (facts.executedShares : Rat) * facts.feeClass.perShare

theorem opening_fee_is_zero_after_threshold_day {facts : OpeningFeeFacts}
    (qualified : facts.thresholdWaivesFee) : facts.fee = 0 := by
  simp [OpeningFeeFacts.fee, qualified]

theorem opening_fee_is_full_before_prior_day_threshold {facts : OpeningFeeFacts}
    (below : facts.greatestEarlierDayFeeTotal < 35000) :
    facts.fee = (facts.executedShares : Rat) * facts.feeClass.perShare := by
  have charged : ¬ facts.thresholdWaivesFee := fun waived => (not_le_of_gt below) waived.2
  simp [OpeningFeeFacts.fee, charged]

theorem opening_fee_threshold_matches_earlier_trading_day {facts : OpeningFeeFacts}
    {earlierTotals : Set Rat} (binds : facts.bindsEarlierTotals earlierTotals) :
    facts.thresholdWaivesFee ↔
      1000000 ≤ facts.priorMonthAddedAverageDailyShares ∧
        ∃ total ∈ earlierTotals, (35000 : Rat) ≤ total := by
  constructor
  · intro waived
    rcases binds.2 with zero | present
    · have impossible : ¬ (35000 : Rat) ≤ 0 := by decide +kernel
      exact (impossible (zero ▸ waived.2)).elim
    · exact ⟨waived.1, _, present, waived.2⟩
  · rintro ⟨qualified, total, present, sufficient⟩
    exact ⟨qualified, sufficient.trans (binds.1 total present)⟩

def OpeningFeeFacts.executionEconomics (facts : OpeningFeeFacts) : ExecutionEconomics Unit where
  fee _ := facts.fee
  rebate _ := 0
  otherRemuneration _ := 0

theorem opening_fee_determinable_from_execution_time_facts {Point : Type*}
    (inScope : Point → Prop) (observed : Point → OpeningFeeFacts) :
    determinableAtExecution inScope observed (fun point => (observed point).executionEconomics) := by
  intro left right _ _ same
  exact congrArg OpeningFeeFacts.executionEconomics same

end MarketMath.Nasdaq.Equity7
