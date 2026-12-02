import MarketMath.Markets.US.Nasdaq.Equity4.CoreEntryChecks

/-! # What Nasdaq's anti-internalization does and does not stop

`Core.Gain.wash_marks_any_value` shows that a holder who can trade with itself marks the
last trade price, and so its valuation, wherever it likes, at no ledger cost. On Nasdaq,
the only rule in this formalization that removes such trades is AIQ (`CoreEntryChecks`):

* `no_self_trade` (there): a resting and an incoming order of the **same active AIQ
  group** never trade;
* `aiq_permits_without_common_group` (here): the AIQ rule admits every trade whose two
  orders have no common AIQ group. That covers orders with no AIQ configuration, and
  orders of two different participants acting together.

So the venue rules block wash trades only when the participant has configured AIQ for
both orders. Collusion between distinct participants, which is a regulatory matter (for
example Exchange Act § 9(a)(1)), is not excluded by any matching rule.
-/

namespace MarketMath.Nasdaq.Equity4.CoreWashTrades

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreEntryChecks

universe u v h a g

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable {Group : Type g}


theorem aiq_permits_without_common_group (env : Environment OrderId Holder Asset Group)
    (state : CState OrderId Holder Asset) {buyer seller : Sigma OrderId} {price quantity : ℚ}
    (noCommon : ¬ ∃ group, env.aiqGroup state buyer = some group ∧ env.aiqGroup state seller = some group) :
    rule env state (.trade buyer seller price quantity) := by
  refine ⟨fun _ ⟨group, b, s, _⟩ => noCommon ⟨group, b, s⟩, fun _ ⟨group, s, b, _⟩ => noCommon ⟨group, b, s⟩⟩

theorem aiq_permits_unconfigured (env : Environment OrderId Holder Asset Group)
    (state : CState OrderId Holder Asset) {buyer seller : Sigma OrderId} {price quantity : ℚ}
    (unconfigured : env.aiqGroup state buyer = none) :
    rule env state (.trade buyer seller price quantity) :=
  aiq_permits_without_common_group env state fun ⟨_, b, _⟩ => by rw [unconfigured] at b; cases b

end MarketMath.Nasdaq.Equity4.CoreWashTrades
