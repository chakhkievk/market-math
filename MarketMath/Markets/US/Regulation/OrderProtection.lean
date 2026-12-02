import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Basic

/-! 17 CFR 242.611 and the corresponding Rule 600 definitions. The statute
sets a standard for written procedures. Individual exception evidence is tracked
at quote and transaction level. -/

namespace MarketMath.US.RegNMS

universe s v a

inductive QuoteSide | bid | offer
inductive StoppedSide | buy | sell
inductive SinglePriceSession | opening | reopening | closing

structure Quotation (Security : Type s) (Center : Type v) where
  security : Security
  center : Center
  side : QuoteSide
  price : Rat
  automatedCenter : Prop
  effectivePlanDissemination : Prop
  automatedVenueBest : Prop

def Quotation.protectedQuote {Security : Type s} {Center : Type v}
    (q : Quotation Security Center) (isNMSStock : Security → Prop) : Prop :=
  isNMSStock q.security ∧ q.automatedCenter ∧ q.effectivePlanDissemination ∧ q.automatedVenueBest

structure Trade (Security : Type s) (Center : Type v) where
  security : Security
  center : Center
  executionPrice : Rat
  inRegularTradingHours : Prop

def superiorQuotePrice (side : QuoteSide) (execution quote : Rat) : Prop :=
  match side with
  | .bid => execution < quote
  | .offer => quote < execution

def Trade.through {Security : Type s} {Center : Type v}
    (trade : Trade Security Center) (quote : Quotation Security Center)
    (isNMSStock : Security → Prop) : Prop :=
  trade.inRegularTradingHours ∧ quote.security = trade.security ∧
    quote.protectedQuote isNMSStock ∧ superiorQuotePrice quote.side trade.executionPrice quote.price

/-- Use the other-center restriction when evaluating an intermarket quote. -/
def Trade.throughAway {Security : Type s} {Center : Type v}
    (trade : Trade Security Center) (quote : Quotation Security Center)
    (isNMSStock : Security → Prop) : Prop :=
  trade.center ≠ quote.center ∧ trade.through quote isNMSStock

structure StoppedOrder where
  side : StoppedSide
  guaranteedAtReceipt : Prop
  forCustomer : Prop
  customerAgreedForThisOrder : Prop
  nationalBidAtExecution : Option Rat
  nationalOfferAtExecution : Option Rat

def StoppedOrder.qualifies (order : StoppedOrder) (execution : Rat) : Prop :=
  order.guaranteedAtReceipt ∧ order.forCustomer ∧ order.customerAgreedForThisOrder ∧
    match order.side with
    | .buy => ∃ bid, order.nationalBidAtExecution = some bid ∧ execution < bid
    | .sell => ∃ offer, order.nationalOfferAtExecution = some offer ∧ offer < execution

structure PriorBest (Security : Type s) (Center : Type v) where
  quote : Quotation Security Center
  secondsBeforeExecution : Rat
  displayedVenueBestAtThatTime : Prop

def PriorBest.qualifies {Security : Type s} {Center : Type v}
    (prior : PriorBest Security Center) (trade : Trade Security Center)
    (passedQuote : Quotation Security Center) : Prop :=
  prior.quote.center = passedQuote.center ∧ prior.quote.security = trade.security ∧
    prior.quote.side = passedQuote.side ∧ prior.displayedVenueBestAtThatTime ∧
    0 < prior.secondsBeforeExecution ∧ prior.secondsBeforeExecution ≤ 1 ∧
    ¬ superiorQuotePrice prior.quote.side trade.executionPrice prior.quote.price

structure ExceptionEvidence (Security : Type s) (Center : Type v) where
  systemFailure : Prop
  materialDelay : Prop
  malfunction : Prop
  regularWay : Prop
  singlePriceCross : Option SinglePriceSession
  quotesAtExecution : Set (Quotation Security Center)
  orderMarkedISO : Prop
  simultaneousISOCovers : Quotation Security Center → Prop
  basedOnQuotedPrice : Prop
  termsReasonablyDeterminableAtCommitment : Prop
  priorBest : Set (PriorBest Security Center)
  stoppedOrder : Option StoppedOrder

inductive Exception611
  | impairedQuotingCenter | nonRegularWay | singlePriceCross | crossedProtectedQuotes
  | markedISO | simultaneousSweep | nonQuotedPrice | priorVenueBest | stoppedOrder

/-- The paragraph (b) exceptions, with venue, timing and order facts supplied
for this execution and the quote under review. -/
def Exception611.holds {Security : Type s} {Center : Type v}
    (trade : Trade Security Center) (passedQuote : Quotation Security Center)
    (isNMSStock : Security → Prop) (evidence : ExceptionEvidence Security Center) :
    Exception611 → Prop
  | .impairedQuotingCenter => evidence.systemFailure ∨ evidence.materialDelay ∨ evidence.malfunction
  | .nonRegularWay => ¬ evidence.regularWay
  | .singlePriceCross => ∃ session, evidence.singlePriceCross = some session
  | .crossedProtectedQuotes =>
      ∃ bid ∈ evidence.quotesAtExecution, ∃ offer ∈ evidence.quotesAtExecution,
        bid.security = trade.security ∧ offer.security = trade.security ∧
        bid.side = .bid ∧ offer.side = .offer ∧ bid.protectedQuote isNMSStock ∧
        offer.protectedQuote isNMSStock ∧ offer.price < bid.price
  | .markedISO => evidence.orderMarkedISO
  | .simultaneousSweep =>
      passedQuote ∈ evidence.quotesAtExecution ∧ evidence.simultaneousISOCovers passedQuote ∧
      ∀ ⦃quote⦄, quote ∈ evidence.quotesAtExecution → trade.throughAway quote isNMSStock →
        evidence.simultaneousISOCovers quote
  | .nonQuotedPrice => ¬ evidence.basedOnQuotedPrice ∧
      ¬ evidence.termsReasonablyDeterminableAtCommitment
  | .priorVenueBest => ∃ prior ∈ evidence.priorBest, prior.qualifies trade passedQuote
  | .stoppedOrder => ∃ order, evidence.stoppedOrder = some order ∧
      order.qualifies trade.executionPrice

/-- An individual transaction/quotation pair for which prevention is a design
objective of the required policies. The exemption predicate denotes a
Commission order whose terms actually apply to the pair. -/
def preventionTarget611 {Security : Type s} {Center : Type v}
    (trade : Trade Security Center) (quote : Quotation Security Center)
    (isNMSStock : Security → Prop) (evidence : ExceptionEvidence Security Center)
    (commissionExemptionApplies : Prop) : Prop :=
  trade.throughAway quote isNMSStock ∧ ¬ commissionExemptionApplies ∧
    ∀ exception : Exception611, ¬ Exception611.holds trade quote isNMSStock evidence exception

theorem exception_excludes_prevention_target {Security : Type s} {Center : Type v}
    {trade : Trade Security Center} {quote : Quotation Security Center} {stock : Security → Prop}
    {evidence : ExceptionEvidence Security Center} {exemption : Prop}
    {exception : Exception611} (allowed : Exception611.holds trade quote stock evidence exception) :
    ¬ preventionTarget611 trade quote stock evidence exemption :=
  fun target => target.2.2 exception allowed

/-- Paragraphs (a) and (c) leave reasonableness and promptness to qualified
evidence over the responsible actors rather than a mechanical fill filter. -/
structure ProcedureAssessment (Actor : Type a) where
  establishedWrittenPolicies : Actor → Prop
  maintainsPolicies : Actor → Prop
  enforcesPolicies : Actor → Prop
  reasonablyDesignedToPreventTargets : Actor → Prop
  reliesOnException : Actor → Exception611 → Prop
  assuresTermsByReasonableDesign : Actor → Exception611 → Prop
  regularlySurveilsEffectiveness : Actor → Prop
  promptlyRemediesDeficiencies : Actor → Prop
  takesReasonableStepsForISO : Actor → Prop

def ProcedureAssessment.satisfies_a {Actor : Type a}
    (assessment : ProcedureAssessment Actor) (center : Actor) : Prop :=
  assessment.establishedWrittenPolicies center ∧ assessment.maintainsPolicies center ∧
    assessment.enforcesPolicies center ∧ assessment.reasonablyDesignedToPreventTargets center ∧
    (∀ ⦃exception⦄, assessment.reliesOnException center exception →
      assessment.assuresTermsByReasonableDesign center exception) ∧
    assessment.regularlySurveilsEffectiveness center ∧ assessment.promptlyRemediesDeficiencies center

def ProcedureAssessment.satisfies_c {Actor : Type a}
    (assessment : ProcedureAssessment Actor) (responsibleForRoutingISO : Actor → Prop)
    (actor : Actor) : Prop :=
  responsibleForRoutingISO actor → assessment.takesReasonableStepsForISO actor

end MarketMath.US.RegNMS
