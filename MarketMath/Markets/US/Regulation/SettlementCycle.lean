import MarketMath.Time.BusinessDays
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-! Settlement contract constraints of 17 CFR 240.15c6-1 and workflow duties
of § 240.15c6-2. The latter concern broker-dealer arrangements and procedures. -/

namespace MarketMath.US.Settlement

universe d a

/-- Classified against the instrument terms, agency status and Commission orders. -/
structure SecurityEvidence where
  exemptedSecurity : Prop
  governmentSecurity : Prop
  municipalSecurity : Prop
  commercialPaper : Prop
  bankersAcceptance : Prop
  commercialBill : Prop
  limitedPartnershipInterest : Prop
  listedOnExchange : Prop
  quotedOnRegisteredAssociationAQS : Prop
  securityBasedSwap : Prop
  commissionOrderExemptsParagraphA : Prop

def SecurityEvidence.excludedFromParagraphA (security : SecurityEvidence) : Prop :=
  security.exemptedSecurity ∨ security.governmentSecurity ∨ security.municipalSecurity ∨
    security.commercialPaper ∨ security.bankersAcceptance ∨ security.commercialBill ∨
    (security.limitedPartnershipInterest ∧
      (¬ security.listedOnExchange ∨ ¬ security.quotedOnRegisteredAssociationAQS)) ∨
    security.securityBasedSwap ∨ security.commissionOrderExemptsParagraphA

structure Dates (Day : Type d) where
  payment : Day
  delivery : Day

structure OfferingEvidence (Day : Type d) where
  saleForCash : Prop
  firmCommitment : Prop
  registeredUnderSecuritiesAct : Prop
  elapsedHoursETOnPricingDay : Rat
  issuerSaleToUnderwriter : Prop
  initialSaleByParticipatingBrokerDealer : Prop
  offeringWideDateAgreedByIssuerAndManagingUnderwriter : Option Day

/-- Paragraph (c)'s cutoff is strictly after 16:30 ET. -/
def OfferingEvidence.paragraphC {Day : Type d} (offering : OfferingEvidence Day) : Prop :=
  offering.saleForCash ∧ offering.firmCommitment ∧ offering.registeredUnderSecuritiesAct ∧
    (33 / 2 : Rat) < offering.elapsedHoursETOnPricingDay ∧
    (offering.issuerSaleToUnderwriter ∨ offering.initialSaleByParticipatingBrokerDealer)

structure Contract (Day : Type d) where
  brokerDealerEffectsSecurityPurchaseOrSaleContract : Prop
  security : SecurityEvidence
  offering : OfferingEvidence Day
  contractDay : Day
  terms : Dates Day
  expresslyAgreedAtTransaction : Option (Dates Day)

def Contract.subjectToA {Day : Type d} (contract : Contract Day) : Prop :=
  contract.brokerDealerEffectsSecurityPurchaseOrSaleContract ∧
    ¬ contract.security.excludedFromParagraphA ∧ ¬ contract.offering.paragraphC

def Contract.subjectToC {Day : Type d} (contract : Contract Day) : Prop :=
  contract.brokerDealerEffectsSecurityPurchaseOrSaleContract ∧ contract.offering.paragraphC

/-- Paragraph (d) is a deemed express agreement only with an offering-wide
date and in the absence of a different express choice by the parties. -/
def Contract.alternateAgreed {Day : Type d} (contract : Contract Day) : Prop :=
  contract.expresslyAgreedAtTransaction = some contract.terms ∨
    (contract.expresslyAgreedAtTransaction = none ∧
      contract.offering.saleForCash ∧ contract.offering.firmCommitment ∧
      contract.offering.offeringWideDateAgreedByIssuerAndManagingUnderwriter =
        some contract.terms.payment ∧ contract.terms.delivery = contract.terms.payment)

variable {Day : Type d}

section
variable [LinearOrder Day]

def Dates.noLaterThan (terms : Dates Day) (deadline : Day) : Prop :=
  terms.payment ≤ deadline ∧ terms.delivery ≤ deadline

/-- The default is interpreted relative to established business-day evidence;
an applicable contract without a deadline witness cannot clear the default. -/
def Contract.complies15c6_1 (contract : Contract Day) (businessDay : Day → Prop) : Prop :=
  (contract.subjectToA → contract.alternateAgreed ∨
    ∃ deadline, BusinessDaysAfter businessDay 1 contract.contractDay deadline ∧
      contract.terms.noLaterThan deadline) ∧
  (contract.subjectToC → contract.alternateAgreed ∨
    ∃ deadline, BusinessDaysAfter businessDay 2 contract.contractDay deadline ∧
      contract.terms.noLaterThan deadline)

theorem standard_delivery_deadline {contract : Contract Day} {businessDay : Day → Prop}
    {deadline : Day} (covered : contract.subjectToA) (defaultApplies : ¬ contract.alternateAgreed)
    (next : BusinessDaysAfter businessDay 1 contract.contractDay deadline)
    (compliant : contract.complies15c6_1 businessDay) : contract.terms.delivery ≤ deadline := by
  obtain agreement | ⟨other, otherNext, within⟩ := compliant.1 covered
  · exact False.elim (defaultApplies agreement)
  · rw [business_days_after_unique next otherNext]
    exact within.2

theorem late_offering_payment_deadline {contract : Contract Day} {businessDay : Day → Prop}
    {deadline : Day} (covered : contract.subjectToC) (defaultApplies : ¬ contract.alternateAgreed)
    (second : BusinessDaysAfter businessDay 2 contract.contractDay deadline)
    (compliant : contract.complies15c6_1 businessDay) : contract.terms.payment ≤ deadline := by
  obtain agreement | ⟨other, otherSecond, within⟩ := compliant.2 covered
  · exact False.elim (defaultApplies agreement)
  · rw [business_days_after_unique second otherSecond]
    exact within.1

end

theorem expressly_agreed_other_terms_override_offering {contract : Contract Day} {terms : Dates Day}
    (express : contract.expresslyAgreedAtTransaction = some terms) (different : terms ≠ contract.terms) :
    ¬ contract.alternateAgreed := by
  rintro (adopted | ⟨absent, _⟩)
  · exact different (Option.some.inj (express.symm.trans adopted))
  · rw [express] at absent
    cases absent

/-- Evidence for the alternatives and the five specified contents of written
policies under Rule 15c6-2. The suffix of the names records the specific duty. -/
structure PostTradeAssessment (Actor : Type a) where
  brokersOrDealers : Actor → Prop
  engagingWithOtherParties : Actor → Prop
  timelyWrittenAgreement : Actor → Prop
  writtenPoliciesEstablished : Actor → Prop
  writtenPoliciesMaintained : Actor → Prop
  writtenPoliciesEnforced : Actor → Prop
  reasonableDesignForTradeDate : Actor → Prop
  identifiesSystemsAndCoordinationProcesses : Actor → Prop
  setsTradeDateTargets : Actor → Prop
  addressesCommunicationDiscrepanciesAndCorrections : Actor → Prop
  identifiesAndAddressesDelays : Actor → Prop
  measuresMonitorsAndDocumentsTimeliness : Actor → Prop

def PostTradeAssessment.complies15c6_2 {Actor : Type a}
    (assessment : PostTradeAssessment Actor) (actor : Actor) (contract : Contract Day) : Prop :=
  assessment.brokersOrDealers actor → assessment.engagingWithOtherParties actor →
    contract.subjectToA →
    assessment.timelyWrittenAgreement actor ∨
      (assessment.writtenPoliciesEstablished actor ∧ assessment.writtenPoliciesMaintained actor ∧
        assessment.writtenPoliciesEnforced actor ∧ assessment.reasonableDesignForTradeDate actor ∧
        assessment.identifiesSystemsAndCoordinationProcesses actor ∧
        assessment.setsTradeDateTargets actor ∧
        assessment.addressesCommunicationDiscrepanciesAndCorrections actor ∧
        assessment.identifiesAndAddressesDelays actor ∧
        assessment.measuresMonitorsAndDocumentsTimeliness actor)

end MarketMath.US.Settlement
