import MarketMath.Markets.US.Regulation.OrderProtection
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-! 17 CFR 242.610. The legal standards governing venue rules and the
arithmetic cap on actual execution fees are represented separately. -/

namespace MarketMath.US.RegNMS

structure QuotationAccessAssessment where
  unfairDiscriminationInhibitsEfficientAccessThroughSROMember : Prop
  substantiallyEquivalentLevelAndCostForDisplayOnly : Prop
  unfairDiscriminationInhibitsEfficientAccessThroughDisplayOnlyIntermediary : Prop

def QuotationAccessAssessment.satisfies610ab (assessment : QuotationAccessAssessment)
    (sroTradingFacilityNMSQuote displayOnlyFacilityNMSQuote : Prop) : Prop :=
  (sroTradingFacilityNMSQuote →
    ¬ assessment.unfairDiscriminationInhibitsEfficientAccessThroughSROMember) ∧
  (displayOnlyFacilityNMSQuote →
    assessment.substantiallyEquivalentLevelAndCostForDisplayOnly ∧
    ¬ assessment.unfairDiscriminationInhibitsEfficientAccessThroughDisplayOnlyIntermediary)

inductive FeeCapSchedule | beforeAmendment | amended

def FeeCapSchedule.perShareRate : FeeCapSchedule → Rat
  | .beforeAmendment => 3 / 1000
  | .amended => 1 / 1000

def FeeCapSchedule.capPerShare (schedule : FeeCapSchedule) (quotePrice : Rat) : Rat :=
  if 1 ≤ quotePrice then schedule.perShareRate else schedule.perShareRate * quotePrice

structure AccessFeeCharge where
  protectedOrRelevantSROBest : Prop
  againstNMSStockQuoteOfThisTradingCenter : Prop
  quotePrice : Rat
  sharesExecutedAgainstQuote : Rat
  /-- Aggregate fees imposed or permitted for this portion of execution. -/
  chargedAccessFees : Rat

def AccessFeeCharge.inScope (execution : AccessFeeCharge) : Prop :=
  execution.protectedOrRelevantSROBest ∧ execution.againstNMSStockQuoteOfThisTradingCenter

def AccessFeeCharge.clears610c (execution : AccessFeeCharge) (schedule : FeeCapSchedule)
    (applicableCommissionExemption : Prop) : Prop :=
  execution.inScope → ¬ applicableCommissionExemption →
    execution.chargedAccessFees ≤
      execution.sharesExecutedAgainstQuote * schedule.capPerShare execution.quotePrice

theorem access_fee_uses_proportional_cap_below_one_dollar {schedule : FeeCapSchedule}
    {price : Rat} (below : price < 1) :
    schedule.capPerShare price = schedule.perShareRate * price := by
  simp [FeeCapSchedule.capPerShare, not_le_of_gt below]

theorem above_cap_cannot_clear_fee_rule {execution : AccessFeeCharge}
    {schedule : FeeCapSchedule} {exempt : Prop}
    (inScope : execution.inScope) (ordinary : ¬ exempt)
    (excess : execution.sharesExecutedAgainstQuote * schedule.capPerShare execution.quotePrice <
      execution.chargedAccessFees) : ¬ execution.clears610c schedule exempt :=
  fun clears => (not_lt_of_ge (clears inScope ordinary)) excess

structure ExecutionEconomics (Category : Type*) where
  fee : Category → Rat
  rebate : Category → Rat
  otherRemuneration : Category → Rat

/-- Every otherwise admissible completion of the known execution-time facts
must agree on each fee and remuneration component. Categories identify the
charges and benefits imposed or permitted by the exchange. -/
def determinableAtExecution {Point Facts Category : Type*} (inScope : Point → Prop)
    (facts : Point → Facts) (economics : Point → ExecutionEconomics Category) : Prop :=
  ∀ ⦃first second⦄, inScope first → inScope second → facts first = facts second →
    economics first = economics second

theorem different_rebate_on_same_known_facts_breaks_determinability
    {Point Facts Category : Type*} {inScope : Point → Prop} {facts : Point → Facts}
    {economics : Point → ExecutionEconomics Category} {left right : Point} {category : Category}
    (first : inScope left) (second : inScope right) (sameFacts : facts left = facts right)
    (different : (economics left).rebate category ≠ (economics right).rebate category) :
    ¬ determinableAtExecution inScope facts economics :=
  fun determines => different (congrArg (fun terms => terms.rebate category)
    (determines first second sameFacts))

inductive LockCross | locks | crosses
  deriving DecidableEq

def locksOrCrosses (bid offer : Rat) : LockCross → Prop
  | .locks => bid = offer
  | .crosses => offer < bid

structure LockCrossRulesAssessment where
  adoptedWrittenRules : Prop
  maintainsRules : Prop
  enforcesRules : Prop
  requiresReasonableAvoidanceOfProtectedLockCross : Prop
  requiresReasonableAvoidanceOfManualLockCrossOfPlanQuote : Prop
  reasonablyDesignedToReconcile : Prop
  prohibitsNonexceptedPatternsOrPractices : Prop

/-- The federal rule addresses the SRO's requirements and their enforcement.
Individual quote events use the venue rules and their applicable exceptions. -/
def LockCrossRulesAssessment.satisfies610e (assessment : LockCrossRulesAssessment) : Prop :=
  assessment.adoptedWrittenRules ∧ assessment.maintainsRules ∧ assessment.enforcesRules ∧
    assessment.requiresReasonableAvoidanceOfProtectedLockCross ∧
    assessment.requiresReasonableAvoidanceOfManualLockCrossOfPlanQuote ∧
    assessment.reasonablyDesignedToReconcile ∧ assessment.prohibitsNonexceptedPatternsOrPractices

theorem lock_and_cross_are_disjoint {bid offer : Rat} (locks : locksOrCrosses bid offer .locks) :
    ¬ locksOrCrosses bid offer .crosses := by
  change bid = offer at locks
  subst offer
  exact lt_irrefl bid

end MarketMath.US.RegNMS
