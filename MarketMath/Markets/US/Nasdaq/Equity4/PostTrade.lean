import MarketMath.Markets.US.Nasdaq.Equity4.BookRelation
import MarketMath.Markets.US.Regulation.SettlementCycle

/-! Equity 4 Rule 4760 and the handoff from an execution to post-trade records.
Operational netting, settlement posting, and exception disclosures are separate
from the participant-facing trade details. -/

namespace MarketMath.Nasdaq.Equity4

universe s v q p d

structure TradeDetails {Security : Type s} (Quantity : Security → Type q) where
  security : Security
  quantity : Quantity security
  price : Rat

structure ClearingTrade {Security : Type s} (Quantity : Security → Type q)
    (Participant : Type p) (Day : Type d) where
  details : TradeDetails Quantity
  buyer : Participant
  seller : Participant
  tradeDate : Day

def ClearingTrade.participantReport {Security : Type s} {Quantity : Security → Type q}
    {Participant : Type p} {Day : Type d} (record : ClearingTrade Quantity Participant Day) :
    TradeDetails Quantity × Day :=
  (record.details, record.tradeDate)

theorem trade_report_invariant_under_contra_change {Security : Type s} {Quantity : Security → Type q}
    {Participant : Type p} {Day : Type d} (record : ClearingTrade Quantity Participant Day)
    (otherBuyer otherSeller : Participant) :
    ({ record with buyer := otherBuyer, seller := otherSeller } : ClearingTrade Quantity Participant Day
    ).participantReport = record.participantReport :=
  rfl

def ClearingTrade.hasExecutionDetails {Security : Type s} {OrderId : Security → Type v}
    {Quantity : Security → Type q} {Participant : Type p} {Day : Type d}
    (record : ClearingTrade Quantity Participant Day) : BookAction OrderId Quantity → Prop
  | .execute (security := security) _ _ amount price _ =>
      record.details = { security := security, quantity := amount, price := price }
  | _ => False

theorem clearing_record_price_matches_execution {Security : Type s} {OrderId : Security → Type v}
    {Quantity : Security → Type q} {Participant : Type p} {Day : Type d}
    {record : ClearingTrade Quantity Participant Day} {security : Security}
    {incoming resting : OrderId security} {amount : Quantity security} {price : Rat}
    {supplemental : Option (Rule4757.SupplementalMatch Rat (Quantity security))}
    (handoff : record.hasExecutionDetails (.execute incoming resting amount price supplemental)) :
    record.participantReport.1.price = price :=
  congrArg TradeDetails.price handoff

/-- For covered in-scope contracts the contractual date is mapped explicitly.
This predicate asserts no legal duty for any other contract. -/
def ClearingTrade.associatedContractMatches {Security : Type s} {Quantity : Security → Type q}
    {Participant : Type p} {Day : Type d} (record : ClearingTrade Quantity Participant Day)
    (contract : US.Settlement.Contract Day) : Prop :=
  record.tradeDate = contract.contractDay

structure IdentityDisclosureEvidence where
  registeredClearingAgencyCeasedToActForParticipantOrClearingFirm : Prop
  agencyDeterminedItWillNotGuaranteeSettlement : Prop
  regulatoryPurpose : Prop
  orderedByArbitrator : Prop
  orderedByCourt : Prop
  bothParticipantsConsent : Prop

def identityDisclosureRequired (evidence : IdentityDisclosureEvidence) : Prop :=
  (evidence.registeredClearingAgencyCeasedToActForParticipantOrClearingFirm ∧
    evidence.agencyDeterminedItWillNotGuaranteeSettlement) ∨
  evidence.regulatoryPurpose ∨ evidence.orderedByArbitrator ∨ evidence.orderedByCourt ∨
  evidence.bothParticipantsConsent

structure MemberDecrementDisclosure where
  anonymousTradeExecuted : Prop
  bothQuotesOrOrdersSubmittedBySameMember : Prop
  memberQuoteOrOrderDecremented : Prop
  memberOptedOut : Prop
  notifiedMemberByEndOfTradeDay : Prop

def MemberDecrementDisclosure.complies (evidence : MemberDecrementDisclosure) : Prop :=
  evidence.anonymousTradeExecuted → evidence.bothQuotesOrOrdersSubmittedBySameMember →
    evidence.memberQuoteOrOrderDecremented → ¬ evidence.memberOptedOut →
    evidence.notifiedMemberByEndOfTradeDay

end MarketMath.Nasdaq.Equity4
