import MarketMath.Markets.US.Nasdaq.Equity4.PostTrade

/-! NSCC Rule 11 §§ 1–2 and the securities-quantity part of Rule 12 § 4.
The quantities are indexed by issue. The signed member position is an
entitlement or obligation against NSCC, not a balance of deposited securities. -/

namespace MarketMath.US.NSCC

open Nasdaq.Equity4
universe s q p d

inductive SettlementParty (Member : Type p)
  | nscc
  | member (value : Member)

structure Leg {Security : Type s} (Quantity : Security → Type q) (Member : Type p) where
  payerAndReceiver : SettlementParty Member
  delivererAndPayee : SettlementParty Member
  details : TradeDetails Quantity

inductive SubmissionKind | bilateralMember | lockedIn

structure AdmissionEvidence where
  eligibleComparedAndRecordedCNSTrade : Prop
  submission : SubmissionKind
  validatedByNSCC : Prop
  comparedByNSCC : Prop
  contraIsMemberOfInterfacingClearingCorporation : Prop
  applicableInterClearingGuaranteeAgreement : Prop

/-- Addendum K requires validation on either route, and NSCC comparison
for bilateral submissions. An interfacing contra requires an agreement. -/
def AdmissionEvidence.guaranteeHasTakenEffect (event : AdmissionEvidence) : Prop :=
  event.validatedByNSCC ∧
    (event.submission = .bilateralMember → event.comparedByNSCC) ∧
    (event.contraIsMemberOfInterfacingClearingCorporation →
      event.applicableInterClearingGuaranteeAgreement)

def AdmissionEvidence.admitsNovation (event : AdmissionEvidence) : Prop :=
  event.eligibleComparedAndRecordedCNSTrade ∧ event.guaranteeHasTakenEffect

def novates {Security : Type s} {Quantity : Security → Type q} {Member : Type p} {Day : Type d}
    (event : AdmissionEvidence) (trade : ClearingTrade Quantity Member Day)
    (sellLeg buyLeg : Leg Quantity Member) : Prop :=
  event.admitsNovation ∧
    sellLeg = ⟨.nscc, .member trade.seller, trade.details⟩ ∧
    buyLeg = ⟨.member trade.buyer, .nscc, trade.details⟩

theorem novation_requires_effective_guarantee {Security : Type s} {Quantity : Security → Type q}
    {Member : Type p} {Day : Type d} {event : AdmissionEvidence}
    {trade : ClearingTrade Quantity Member Day} {sellLeg buyLeg : Leg Quantity Member}
    (operated : novates event trade sellLeg buyLeg) : event.guaranteeHasTakenEffect :=
  operated.1.2

theorem nscc_is_counterparty_on_both_legs {Security : Type s} {Quantity : Security → Type q}
    {Member : Type p} {Day : Type d} {event : AdmissionEvidence}
    {trade : ClearingTrade Quantity Member Day} {sellLeg buyLeg : Leg Quantity Member}
    (operated : novates event trade sellLeg buyLeg) :
    sellLeg.payerAndReceiver = .nscc ∧ buyLeg.delivererAndPayee = .nscc := by
  rw [operated.2.1, operated.2.2]
  exact ⟨rfl, rfl⟩

variable {Security : Type s} {Units : Security → Type q} {Member : Type p}

abbrev Positions (Member : Type p) (Units : Security → Type q) :=
  (member : Member) → (security : Security) → Units security

/-- Opening fails plus settlement-day traded volume, with the posted signed
position maintained by issue and member. Other CNS accounting adjustments
need their own components. -/
def netsPosition [∀ security, AddCommGroup (Units security)]
    (openFails buyVolume sellVolume report : Positions Member Units) : Prop :=
  ∀ member security, report member security =
    openFails member security + (buyVolume member security - sellVolume member security)

theorem net_position_unique [∀ security, AddCommGroup (Units security)]
    {openFails buyVolume sellVolume left right : Positions Member Units}
    (l : netsPosition openFails buyVolume sellVolume left)
    (r : netsPosition openFails buyVolume sellVolume right) : left = right := by
  funext member security
  exact (l member security).trans (r member security).symm

theorem balanced_new_volume_preserves_open_position [∀ security, AddCommGroup (Units security)]
    {openFails buyVolume sellVolume report : Positions Member Units}
    (netted : netsPosition openFails buyVolume sellVolume report) (member : Member)
    (security : Security) (balanced : buyVolume member security = sellVolume member security) :
    report member security = openFails member security := by
  rw [netted member security, balanced, sub_self, add_zero]

/-- Rule 12 § 4 leaves the short position unchanged when the depository's
instruction to deliver does not take effect. Signed short positions are negative. -/
def shortDeliveryPositionEffect {Amount : Type q} [Add Amount] (effective : Prop)
    (before quantity after : Amount) : Prop :=
  (effective → after = before + quantity) ∧ (¬ effective → after = before)

theorem ineffective_delivery_preserves_short_position {Amount : Type q} [Add Amount]
    {effective : Prop} {before quantity after : Amount}
    (rule : shortDeliveryPositionEffect effective before quantity after)
    (ineffective : ¬ effective) : after = before :=
  rule.2 ineffective

end MarketMath.US.NSCC
