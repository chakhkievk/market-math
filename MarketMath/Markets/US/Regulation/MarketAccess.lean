/-! 17 CFR 240.15c3-5. Evidence describes assessments of controls, as required by
the standard of reasonable design, and their allocation between actors. -/

namespace MarketMath.US.MarketAccess

inductive Control
  | aggregateExposure | erroneousOrder | preEntryCompliance | restrictedSecurities
  | authorizedAccess | immediateSurveillanceReport
  deriving DecidableEq

def Control.regulatory : Control → Prop
  | .aggregateExposure | .erroneousOrder => False
  | _ => True

structure Activity where
  brokerDealerHasOrProvidesMarketAccess : Prop
  /-- This activity is on behalf of an exchange or ATS solely in the stated
  capacity of accessing protected quotations under Rule 611 for NMS stocks. -/
  protectedQuoteRoutingForVenue : Prop

/-- In the absence of an applicable Commission exemption, the narrow routing
exception retains the erroneous-order control. -/
def Activity.requiresControl (activity : Activity) (control : Control) : Prop :=
  activity.brokerDealerHasOrProvidesMarketAccess ∧
    (¬ activity.protectedQuoteRoutingForVenue ∨ control = .erroneousOrder)

structure Allocation where
  reasonableAllocation : Prop
  writtenContract : Prop
  thoroughDueDiligence : Prop
  customerIsRegisteredBrokerDealer : Prop
  reasonableBasisForBetterAccessAndImplementation : Prop

def Allocation.permitted (allocation : Allocation) (control : Control) : Prop :=
  control.regulatory ∧ allocation.reasonableAllocation ∧ allocation.writtenContract ∧
    allocation.thoroughDueDiligence ∧ allocation.customerIsRegisteredBrokerDealer ∧
    allocation.reasonableBasisForBetterAccessAndImplementation

structure Assessment where
  controlsAndProceduresEstablishedDocumentedMaintained : Prop
  systemReasonablyDesignedForRisks : Prop
  recordsOfControlsAndProceduresPreserved : Prop
  reasonablyDesigned : Control → Prop
  directExclusiveBrokerControl : Control → Prop
  allocation : Control → Option Allocation
  effectivenessReviewSystemEstablishedDocumentedMaintained : Prop
  issuesPromptlyAddressed : Prop
  reviewedAtLeastAnnuallyInWriting : Prop
  reviewProceduresAndDocumentationPreserved : Prop
  chiefExecutiveCertifiedAnnually : Prop
  certificationsPreserved : Prop

/-- Wholesale exemption under paragraph (f) is a case fact; an exemption
limited to particular provisions requires a more granular scope assessment. -/
def Assessment.satisfies15c3_5 (assessment : Assessment) (activity : Activity)
    (fullExemptionApplies : Prop) : Prop :=
  ¬ fullExemptionApplies →
    (∀ control, activity.requiresControl control → assessment.reasonablyDesigned control) ∧
    (activity.brokerDealerHasOrProvidesMarketAccess → ¬ activity.protectedQuoteRoutingForVenue →
      assessment.controlsAndProceduresEstablishedDocumentedMaintained ∧
      assessment.systemReasonablyDesignedForRisks ∧
      assessment.recordsOfControlsAndProceduresPreserved ∧
      (∀ control, assessment.directExclusiveBrokerControl control ∨
        ∃ allocation, assessment.allocation control = some allocation ∧ allocation.permitted control) ∧
      assessment.effectivenessReviewSystemEstablishedDocumentedMaintained ∧
      assessment.issuesPromptlyAddressed ∧ assessment.reviewedAtLeastAnnuallyInWriting ∧
      assessment.reviewProceduresAndDocumentationPreserved ∧
      assessment.chiefExecutiveCertifiedAnnually ∧ assessment.certificationsPreserved)

theorem protected_quote_router_retains_erroneous_order_control {activity : Activity}
    (covered : activity.brokerDealerHasOrProvidesMarketAccess) :
    activity.requiresControl .erroneousOrder := ⟨covered, Or.inr rfl⟩

theorem erroneous_order_control_cannot_be_allocated {allocation : Allocation} :
    ¬ allocation.permitted .erroneousOrder := fun permitted => permitted.1

theorem allocation_does_not_remove_system_responsibility {assessment : Assessment}
    {activity : Activity} {exempt : Prop}
    (compliant : assessment.satisfies15c3_5 activity exempt) (nonexempt : ¬ exempt)
    (covered : activity.brokerDealerHasOrProvidesMarketAccess)
    (ordinary : ¬ activity.protectedQuoteRoutingForVenue) :
    assessment.controlsAndProceduresEstablishedDocumentedMaintained ∧
      assessment.systemReasonablyDesignedForRisks :=
  ⟨((compliant nonexempt).2 covered ordinary).1, ((compliant nonexempt).2 covered ordinary).2.1⟩

end MarketMath.US.MarketAccess
