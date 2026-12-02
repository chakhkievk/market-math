import Mathlib.Data.Set.Basic

/-! Nasdaq Equity 4 Rule 4758(b), (d). An incident can cover several positions.
Assessment, clocks and third-party conduct are evidenced by the environment. -/

namespace MarketMath.Nasdaq.Equity4.Rule4758

structure RoutingBrokerEvidence where
  nesAsNasdaqFacility : Prop
  routesAsNasdaqInstructed : Prop
  directlyOrViaUnaffiliatedBrokerDealers : Prop
  maintainsOrderTermsAndInstructions : Prop
  nesBusinessIsOutboundOrCommissionApproved : Prop
  nesExaminerUnaffiliatedSRO : Prop
  noRoutingBrokerExaminedByNasdaqOrAffiliate : Prop
  nasdaqResponsibleForRelevantFilings : Prop
  nesSubjectToExchangeNondiscrimination : Prop
  facilityAttributionAndExchangeActOversight : Prop
  recordsAlwaysAvailableForCommissionInspectionAndCopying : Prop
  maintainsReasonablyDesignedInformationControls : Prop

def RoutingBrokerEvidence.satisfies_b (evidence : RoutingBrokerEvidence) : Prop :=
  evidence.nesAsNasdaqFacility ∧ evidence.routesAsNasdaqInstructed ∧
    evidence.directlyOrViaUnaffiliatedBrokerDealers ∧ evidence.maintainsOrderTermsAndInstructions ∧
    evidence.nesBusinessIsOutboundOrCommissionApproved ∧ evidence.nesExaminerUnaffiliatedSRO ∧
    evidence.noRoutingBrokerExaminedByNasdaqOrAffiliate ∧ evidence.nasdaqResponsibleForRelevantFilings ∧
    evidence.nesSubjectToExchangeNondiscrimination ∧ evidence.facilityAttributionAndExchangeActOversight ∧
    evidence.recordsAlwaysAvailableForCommissionInspectionAndCopying ∧
    evidence.maintainsReasonablyDesignedInformationControls

def entryAfterOptOut (ioc otherAvailableAndIneligibleForRouting : Prop) : Prop :=
  ioc ∨ otherAvailableAndIneligibleForRouting

inductive AffectedSystem | nasdaq | nes | destination | unaffiliatedRouter

def AffectedSystem.cancellationSite : AffectedSystem → Prop
  | .nasdaq | .nes | .destination => True
  | .unaffiliatedRouter => False

def incidentCancellationPermitted (site : AffectedSystem)
    (technicalOrSystemsIssue necessaryForFairAndOrderlyMarketsDetermination : Prop) : Prop :=
  site.cancellationSite ∧ technicalOrSystemsIssue ∧ necessaryForFairAndOrderlyMarketsDetermination

def cancellationNoticeDue (cancelled noticeAsSoonAsPracticableToAffectedMembers : Prop) : Prop :=
  cancelled → noticeAsSoonAsPracticableToAffectedMembers

structure ErrorPositionEvidence where
  resultsFromCoveredIssueAffectingOrders : Prop
  memberOrderExecutedOnNasdaqAndAutomaticallyProcessedLockedIn : Prop

def ErrorPositionEvidence.eligible (position : ErrorPositionEvidence) : Prop :=
  position.resultsFromCoveredIssueAffectingOrders ∧
    ¬ position.memberOrderExecutedOnNasdaqAndAutomaticallyProcessedLockedIn

def mayAssumeMemberTradeSide (technicalOrSystemsIssueCausesInvalidClearingInstructions : Prop) : Prop :=
  technicalOrSystemsIssueCausesInvalidClearingInstructions

def incomingMemberPositionPermitted (nesAssumesMemberTradeSide
    technicalOrSystemsIssueCausesInvalidClearingInstructions : Prop) : Prop :=
  nesAssumesMemberTradeSide ∧
    mayAssumeMemberTradeSide technicalOrSystemsIssueCausesInvalidClearingInstructions

theorem automatically_locked_in_nasdaq_trade_excluded_from_error_positions
    {position : ErrorPositionEvidence}
    (locked : position.memberOrderExecutedOnNasdaqAndAutomaticallyProcessedLockedIn) :
    ¬ position.eligible := fun eligible => eligible.2 locked

structure IncidentEvidence (Position : Type*) where
  resultingErrorPositions : Set Position
  determinedInformationAccurateAndSufficientIncludingClearing : Prop
  determinedTimeSufficientUnderOrdinaryClearingDeadlines : Prop
  determinedToCancelAllAffectedOrders : Prop
  determinationAndAssignmentsNondiscriminatory : Prop
  retainedDeterminationAssignmentAndLiquidationRecords : Prop
  liquidationAsSoonAsPracticable : Prop
  thirdPartyBrokerHasCompleteTimeAndPriceDiscretion : Prop
  nesExercisedNoInfluenceOrControlOverTrading : Prop
  effectiveReasonablyDesignedLiquidationInformationControls : Prop

def IncidentEvidence.assignmentConditions {Position : Type*} (incident : IncidentEvidence Position) :
    Prop :=
  incident.determinedInformationAccurateAndSufficientIncludingClearing ∧
    incident.determinedTimeSufficientUnderOrdinaryClearingDeadlines ∧
    ¬ incident.determinedToCancelAllAffectedOrders

inductive Resolution (Position : Type*)
  | assign (positions : Set Position)
  | liquidate (positions : Set Position)

/-- Every error position resulting from a particular incident receives the
same prescribed treatment. Evidence of which member receives an assigned
position belongs to the underlying clearing record. -/
def IncidentEvidence.resolves {Position : Type*} (incident : IncidentEvidence Position)
    (resolution : Resolution Position) : Prop :=
  incident.determinationAndAssignmentsNondiscriminatory ∧
    incident.retainedDeterminationAssignmentAndLiquidationRecords ∧
    match resolution with
    | .assign positions =>
        positions = incident.resultingErrorPositions ∧ incident.assignmentConditions
    | .liquidate positions =>
        positions = incident.resultingErrorPositions ∧ ¬ incident.assignmentConditions ∧
          incident.liquidationAsSoonAsPracticable ∧
          incident.thirdPartyBrokerHasCompleteTimeAndPriceDiscretion ∧
          incident.nesExercisedNoInfluenceOrControlOverTrading ∧
          incident.effectiveReasonablyDesignedLiquidationInformationControls

theorem cancel_all_determination_precludes_assignment {Position : Type*}
    {incident : IncidentEvidence Position} {positions : Set Position}
    (canceledAll : incident.determinedToCancelAllAffectedOrders) :
    ¬ incident.resolves (.assign positions) :=
  fun assignment => assignment.2.2.2.2.2 canceledAll

theorem resolution_covers_all_incident_error_positions {Position : Type*}
    {incident : IncidentEvidence Position} {resolution : Resolution Position}
    (done : incident.resolves resolution) :
    (match resolution with | .assign positions | .liquidate positions => positions) =
      incident.resultingErrorPositions := by
  cases resolution <;> exact done.2.2.1

theorem incident_cannot_be_both_assigned_and_liquidated {Position : Type*}
    {incident : IncidentEvidence Position} {assigned liquidated : Set Position}
    (assignment : incident.resolves (.assign assigned))
    (liquidation : incident.resolves (.liquidate liquidated)) : False :=
  liquidation.2.2.2.1 assignment.2.2.2

end MarketMath.Nasdaq.Equity4.Rule4758
