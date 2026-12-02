import Mathlib.Data.Set.Basic

/-! Cancellation scope under Equity 4 Rule 4761. The source lists examples
of issuer corporate actions, so the input classification remains extensible. -/

namespace MarketMath.Nasdaq.Equity4

universe s v

structure IssuerActionView {Security : Type s} (OrderId : Security → Type v) where
  qualifyingIssuerAction : Security → Prop
  nasdaqMarketCenterEligible : Security → Prop
  immediatelyBeforeFourAMOpeningOnExDate : Security → Prop
  openResidentInterest : (security : Security) → OrderId security → Prop

def IssuerActionView.cancellationScope {Security : Type s} {OrderId : Security → Type v}
    (view : IssuerActionView OrderId) : Set (Sigma OrderId) :=
  {order | view.qualifyingIssuerAction order.1 ∧ view.nasdaqMarketCenterEligible order.1 ∧
    view.immediatelyBeforeFourAMOpeningOnExDate order.1 ∧
    view.openResidentInterest order.1 order.2}

end MarketMath.Nasdaq.Equity4
