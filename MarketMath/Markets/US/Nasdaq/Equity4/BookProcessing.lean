import MarketMath.Execution.Decrement
import Mathlib.Order.Defs.LinearOrder

/-!
# Nasdaq Equity 4, Rule 4757 (revision operative November 21, 2026)

The predicates constrain evidence from a documented execution. They are local
contracts on a single order or match within Rule 4757's book-processing scope.
-/

namespace MarketMath.Nasdaq.Equity4.Rule4757

universe p q

/-- Operative date of the selected Rule 4757 revision, SR-NASDAQ-2026-092. -/
def revisionOperative : String := "2026-11-21"

/-- All quantities refer to a single order in a single instrument quantity unit.
The observation spans the execution decrement, before any separate event. -/
structure OrderDecrement (Q : Type q) where
  before : Q
  executed : Q
  remaining : Q

/-- Rule 4757(a)(2), as an exact balance on its local quantity view. -/
def decrement {Q : Type q} [Add Q] (fill : OrderDecrement Q) : Prop :=
  Debits fill.before fill.executed fill.remaining

theorem decrement_full_iff {Q : Type q} [AddCancelCommMonoid Q]
    {fill : OrderDecrement Q} (h : decrement fill) :
    fill.remaining = 0 ↔ fill.before = fill.executed :=
  Debits.remaining_zero_iff h

inductive Side where
  | buy
  | sell

/-- The two prices come from one instrument's applicable NBBO. -/
structure TwoSidedNBBO (Price : Type p) where
  bestBid : Price
  bestOffer : Price

def TwoSidedNBBO.onSide {Price : Type p} (quote : TwoSidedNBBO Price) (side : Side) : Price :=
  match side with
  | .buy => quote.bestBid
  | .sell => quote.bestOffer

/-- Evidence at a Supplemental match. The pass, applicable hours and input sizes
are supplied by the semantic adapter described in the registry. -/
structure SupplementalMatch (Price : Type p) (Q : Type q) where
  hasRoutingAttribute : Prop
  insideSpecifiedWindow : Prop
  insideRegularMarketHours : Prop
  incomingNotFullyExecutedAfterABC : Prop
  nbbo : TwoSidedNBBO Price
  restingSide : Side
  executionPrice : Price
  incomingSizeInTest : Q
  availableSupplementalSizeAtIncomingPrice : Q

/-- Necessary conditions from 4757(a)(1)(D), with the side convention and
Regular Market Hours restriction from 4702(b)(6)(B). -/
def supplementalNecessary {Price : Type p} {Q : Type q}
    [LT Price] [LE Q] (matchEvidence : SupplementalMatch Price Q) : Prop :=
  matchEvidence.hasRoutingAttribute ∧ matchEvidence.insideSpecifiedWindow ∧
    matchEvidence.insideRegularMarketHours ∧ matchEvidence.incomingNotFullyExecutedAfterABC ∧
    matchEvidence.executionPrice = matchEvidence.nbbo.onSide matchEvidence.restingSide ∧
    matchEvidence.incomingSizeInTest ≤ matchEvidence.availableSupplementalSizeAtIncomingPrice ∧
    matchEvidence.nbbo.bestBid < matchEvidence.nbbo.bestOffer

theorem supplemental_excludes_locked_or_crossed {Price : Type p} {Q : Type q}
    [LinearOrder Price] [LE Q] {evidence : SupplementalMatch Price Q}
    (h : supplementalNecessary evidence) :
    ¬ evidence.nbbo.bestOffer ≤ evidence.nbbo.bestBid := by
  obtain ⟨_, _, _, _, _, _, openQuote⟩ := h
  exact not_le_of_gt openQuote

theorem supplemental_excludes_insufficient_size {Price : Type p} {Q : Type q}
    [LT Price] [Preorder Q] {evidence : SupplementalMatch Price Q}
    (h : supplementalNecessary evidence) :
    ¬ evidence.availableSupplementalSizeAtIncomingPrice < evidence.incomingSizeInTest := by
  obtain ⟨_, _, _, _, _, enough, _⟩ := h
  exact not_lt_of_ge enough

end MarketMath.Nasdaq.Equity4.Rule4757
