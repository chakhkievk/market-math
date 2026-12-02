import MarketMath.Markets.US.Nasdaq.Equity4.BookRelation
import MarketMath.Markets.US.Nasdaq.Equity4.ShortSalePriceTest

/-! Composition of the exact quote references, short-sale gate and quantity
rules on one Nasdaq book action. External evidence is indexed by security. -/

namespace MarketMath.Nasdaq.Equity4

open Rule4757 Rule4759 Rule4763
universe u v q i
variable {Security : Type u} {OrderId : Security → Type v} {Quantity : Security → Type q}
variable [∀ security, AddCancelCommMonoid (Quantity security)]
variable [∀ security, LinearOrder (Quantity security)]

structure BookEvidence (OrderId : Security → Type v) where
  quotations : Security → SelectedSnapshot
  shortSaleRestriction : Security → RestrictionView
  saleMark : (security : Security) → OrderId security → SaleMark
  initialDisplay : (security : Security) → OrderId security → Option InitialDisplay
  issuerActionView : IssuerActionView OrderId

def BookEvidence.agreesWithAction (evidence : BookEvidence OrderId) :
    BookAction OrderId Quantity → Prop
  | .checkLimit (security := security) _ entry _ =>
      entry.inScope → (evidence.quotations security).bindsLOPReference entry
  | .execute (security := security) incoming resting _ price supplemental =>
      let snapshot := evidence.quotations security
      let short := evidence.shortSaleRestriction security
      let clears := fun order : OrderId security =>
        executionOrDisplayClears short (evidence.saleMark security order)
          (evidence.initialDisplay security order) price
      let needsBid := short.operates ∧
        ((evidence.saleMark security incoming = .shortSale ∧
            ¬ grandfathered (evidence.initialDisplay security incoming)) ∨
          (evidence.saleMark security resting = .shortSale ∧
            ¬ grandfathered (evidence.initialDisplay security resting)))
      (needsBid → short.bindsSelectedBid snapshot) ∧ clears incoming ∧ clears resting ∧
      match supplemental with
      | none => True
      | some observed => snapshot.bindsNBBO observed.nbbo
  | .disposeSupplemental .. | .cancelSelfMatch .. => True
  | .cancelForIssuerAction affected => affected = evidence.issuerActionView.cancellationScope

def withObservedBookRules {Input : Type i}
    (candidate : OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity))
    (observe : QuantityBook OrderId Quantity → Input → BookEvidence OrderId) :
    OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity) :=
  (withEquity4BookRules candidate).restrict
    fun before input action _ => (observe before input).agreesWithAction action

theorem observed_limit_check_uses_selected_reference {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity)}
    {observe : QuantityBook OrderId Quantity → Input → BookEvidence OrderId}
    {before after : QuantityBook OrderId Quantity} {input : Input}
    {security : Security} {order : OrderId security} {entry : LOPEntry} {rejected : Bool}
    (step : (withObservedBookRules candidate observe).step before input
      (.checkLimit order entry rejected) after) :
    (entry.inScope → ((observe before input).quotations security).bindsLOPReference entry) ∧
      (rejected = true ↔ entry.rejects) :=
  ⟨step.2, step.1.2.1⟩

theorem lop_rejection_requires_observed_reference {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity)}
    {observe : QuantityBook OrderId Quantity → Input → BookEvidence OrderId}
    {before after : QuantityBook OrderId Quantity} {input : Input}
    {security : Security} {order : OrderId security} {entry : LOPEntry}
    (step : (withObservedBookRules candidate observe).step before input
      (.checkLimit order entry true) after) :
    ((observe before input).quotations security).bindsLOPReference entry := by
  have assessment := observed_limit_check_uses_selected_reference step
  exact assessment.1 (assessment.2.mp rfl).1

theorem issuer_action_clears_every_eligible_resident_order {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId Quantity) Input (BookAction OrderId Quantity)}
    {observe : QuantityBook OrderId Quantity → Input → BookEvidence OrderId}
    {before after : QuantityBook OrderId Quantity} {input : Input} {affected : Set (Sigma OrderId)}
    {security : Security} {order : OrderId security}
    (step : (withObservedBookRules candidate observe).step before input
      (.cancelForIssuerAction affected) after)
    (required : (⟨security, order⟩ : Sigma OrderId) ∈
      (observe before input).issuerActionView.cancellationScope) : after security order = 0 := by
  have scope : affected = (observe before input).issuerActionView.cancellationScope := step.2
  exact step.1.2.1 security order (scope.symm ▸ required)

end MarketMath.Nasdaq.Equity4
