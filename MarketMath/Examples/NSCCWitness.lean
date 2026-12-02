import MarketMath.Markets.US.Clearing.LossAllocation
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-! # Witnesses for CNS allocation and the loss waterfall

1. **Allocation.** Two longs in one issue: a Buy-In Intent expiring today for 5 shares
   (long 1 day) and a Standing Priority long of 10 shares (long 7 days). The order is
   a valid Procedure VII order even though the standing long is older. With 8 shares
   received, the buy-in long gets all 5 and the standing long 3.
2. **Waterfall.** A loss of 100 against defaulter resources of 30 and a Corporate
   Contribution of 20 (half of a General Business Risk Capital Requirement of 40) leaves
   50 to mutualize. Two members with Average RFDs 60 and 40 pay 30 and 20. With a round
   cap of 100, a loss of 250 is allocated in three rounds.
-/

namespace MarketMath.Examples.NSCCWitness

open MarketMath.US.NSCC.CNSAllocation MarketMath.US.NSCC.LossAllocation

def buyInLong : LongPosition ℕ := ⟨0, .buyInExpiringToday, 1, 7, 5⟩
def standingLong : LongPosition ℕ := ⟨1, .standing 3, 7, 2, 10⟩

theorem order_is_valid : Ordered [buyInLong, standingLong] := by
  have := buy_in_before_standing buyInLong standingLong (Or.inl rfl) 3 rfl
  simp [Ordered, this.le]

theorem buy_in_filled : fill 8 (demandOf [buyInLong, standingLong]) 0 = 5 := by decide

theorem standing_gets_rest : fill 8 (demandOf [buyInLong, standingLong]) 1 = 3 := by decide

theorem eight_delivered : ∑ i ∈ Finset.range 2, fill 8 (demandOf [buyInLong, standingLong]) i = 8 := by
  decide

def default : Waterfall := ⟨100, 30, corporateContribution 40⟩

theorem fifty_mutualized : default.mutualized = 50 := by
  rw [mutualized_eq default (by norm_num [default, corporateContribution])]
  norm_num [default, corporateContribution]

theorem members_pay_only_after_layers :
    default.fromDefaulter = 30 ∧ default.fromCorporation = 20 := by
  have layers := mutualized_only_after default (by norm_num [default, corporateContribution])
    (by rw [fifty_mutualized]; norm_num)
  rw [layers.1, layers.2]
  norm_num [default, corporateContribution]

def averageRFD (member : Fin 2) : ℚ := if member = 0 then 60 else 40

theorem first_member_pays : share Finset.univ averageRFD 50 0 = 30 := by
  norm_num [share, averageRFD, Fin.sum_univ_two]

theorem second_member_pays : share Finset.univ averageRFD 50 1 = 20 := by
  norm_num [share, averageRFD, Fin.sum_univ_two]

theorem three_rounds : remaining 250 100 3 = 0 := by
  rw [remaining_after_rounds (by norm_num) (by norm_num)]
  norm_num

theorem two_rounds_not_enough : remaining 250 100 2 = 50 := by
  rw [remaining_after_rounds (by norm_num) (by norm_num)]
  norm_num

end MarketMath.Examples.NSCCWitness
