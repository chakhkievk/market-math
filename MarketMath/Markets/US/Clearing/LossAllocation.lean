import MarketMath.Markets.US.Clearing.CNSAllocation
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The NSCC loss allocation waterfall (Rule 4 §§ 3–6)

NSCC Rules & Procedures, edition effective October 31, 2025:

* **§ 3.** A Member's unsatisfied obligation is met first from its Actual Deposit to the
  Clearing Fund and any amounts under a cross-guaranty agreement.
* **§ 4.** Defaulting Member Events and Declared Non-Default Loss Events within ten
  Business Days form one **Event Period**. What § 3 leaves is met by the **Corporate
  Contribution**, and the rest is allocated to Members ratably. A Member's pro rata share
  in a round is its Average RFD (the average Required Fund Deposit over the preceding
  seventy Business Days) divided by the sum of the Average RFDs of the Members in the
  round. A round is limited by the **round cap**, the sum of the Members' **Loss
  Allocation Caps** (each the greater of the Required Fund Deposit on the first day of the
  Event Period and the Average RFD). Rounds continue until the losses are allocated.
  Payment is due on the second Business Day after a Loss Allocation Notice. A Member has
  five Business Days from the first notice of a round to elect to withdraw.
* **§ 5.** The Corporate Contribution is fifty percent of the General Business Risk
  Capital Requirement. For Event Periods within the next 250 Business Days after it is
  used, it is reduced to the unused remainder.
* **§ 6.** A withdrawal takes effect no later than ten Business Days after the
  notification period ends. A withdrawing Member's aggregate obligation is limited to its
  Loss Allocation Cap.

Proved:

* `waterfall_total`: the defaulter, NSCC and the membership together bear exactly the loss.
  `mutualized_eq` gives `max 0 (loss - resources - contribution)`, and
  `mutualized_only_after` shows members pay only after both earlier layers are exhausted;
* `shares_sum`: the pro rata shares add up to the round's amount. `share_le_cap`: no
  Member pays more than its Loss Allocation Cap when the round stays within the Average
  RFDs;
* `remaining_after_rounds` and `rounds_finish`: after `k` rounds, `max 0 (loss - k·cap)`
  remains, so finitely many rounds allocate every loss;
* `contribution_across_periods`: two Event Periods within 250 Business Days draw at most
  one Corporate Contribution in total;
* `withdrawal_effective_by`: a withdrawal takes effect within fifteen Business Days of a
  round's first notice;
* `collection_balanced` and `collection_covers`: collecting a round in cash from the
  Members is a balanced movement on the universal ledger, and NSCC receives exactly the
  round's amount.
-/

namespace MarketMath.US.NSCC.LossAllocation

open Finset

/-! ## The waterfall -/

structure Waterfall where
  loss : ℚ
  /-- The defaulter's Actual Deposit and cross-guaranty amounts (§ 3). -/
  defaulterResources : ℚ
  /-- The Corporate Contribution available for the Event Period (§ 5). -/
  corporateContribution : ℚ

def Waterfall.fromDefaulter (w : Waterfall) : ℚ := min w.loss w.defaulterResources

def Waterfall.fromCorporation (w : Waterfall) : ℚ :=
  min (w.loss - w.fromDefaulter) w.corporateContribution

def Waterfall.mutualized (w : Waterfall) : ℚ := w.loss - w.fromDefaulter - w.fromCorporation

theorem waterfall_total (w : Waterfall) :
    w.fromDefaulter + w.fromCorporation + w.mutualized = w.loss := by
  unfold Waterfall.mutualized
  ring

theorem mutualized_eq (w : Waterfall)
    (contribution : 0 ≤ w.corporateContribution) :
    w.mutualized = max 0 (w.loss - w.defaulterResources - w.corporateContribution) := by
  unfold Waterfall.mutualized Waterfall.fromCorporation Waterfall.fromDefaulter
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem mutualized_nonneg (w : Waterfall)
    (contribution : 0 ≤ w.corporateContribution) : 0 ≤ w.mutualized := by
  rw [mutualized_eq w contribution]
  exact le_max_left _ _

/-- Members are charged only after the defaulter's resources and the Corporate
Contribution are exhausted. -/
theorem mutualized_only_after (w : Waterfall) (contribution : 0 ≤ w.corporateContribution)
    (positive : 0 < w.mutualized) :
    w.fromDefaulter = w.defaulterResources ∧ w.fromCorporation = w.corporateContribution := by
  unfold Waterfall.mutualized Waterfall.fromCorporation Waterfall.fromDefaulter at *
  simp only [min_def] at *
  constructor <;> split_ifs at * <;> linarith

/-! ## The Corporate Contribution (§ 5) -/

def corporateContribution (generalBusinessRiskCapital : ℚ) : ℚ := generalBusinessRiskCapital / 2

/-- Two Event Periods within 250 Business Days draw at most one contribution in total. -/
theorem contribution_across_periods {amount firstUse secondUse : ℚ}
    (_first : firstUse ≤ amount) (second : secondUse ≤ amount - firstUse) :
    firstUse + secondUse ≤ amount := by linarith

/-! ## Event Periods and timing (§§ 4, 6) -/

def EventPeriod.contains (start day : ℕ) : Prop := start ≤ day ∧ day < start + 10

def paymentDue (noticeIssued : ℕ) : ℕ := noticeIssued + 2

def withdrawalWindowEnd (firstNotice : ℕ) : ℕ := firstNotice + 5

def WithdrawalTimely (firstNotice notifiedOn effective : ℕ) : Prop :=
  firstNotice ≤ notifiedOn ∧ notifiedOn ≤ withdrawalWindowEnd firstNotice ∧
    effective ≤ withdrawalWindowEnd firstNotice + 10

theorem withdrawal_effective_by {firstNotice notifiedOn effective : ℕ}
    (timely : WithdrawalTimely firstNotice notifiedOn effective) : effective ≤ firstNotice + 15 := by
  have := timely.2.2
  unfold withdrawalWindowEnd at this
  omega

theorem payment_before_window_closes (noticeIssued : ℕ) :
    paymentDue noticeIssued < withdrawalWindowEnd noticeIssued := by
  unfold paymentDue withdrawalWindowEnd
  omega

/-! ## Pro rata shares and caps (§ 4) -/

variable {Member : Type*}

def share (members : Finset Member) (averageRFD : Member → ℚ) (amount : ℚ) (member : Member) : ℚ :=
  amount * averageRFD member / ∑ m ∈ members, averageRFD m

def lossAllocationCap (rfdFirstDay averageRFD : Member → ℚ) (member : Member) : ℚ :=
  max (rfdFirstDay member) (averageRFD member)

def roundCap (members : Finset Member) (rfdFirstDay averageRFD : Member → ℚ) : ℚ :=
  ∑ m ∈ members, lossAllocationCap rfdFirstDay averageRFD m

theorem shares_sum (members : Finset Member) (averageRFD : Member → ℚ) (amount : ℚ)
    (positive : 0 < ∑ m ∈ members, averageRFD m) :
    ∑ m ∈ members, share members averageRFD amount m = amount := by
  unfold share
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

theorem share_le_cap (members : Finset Member) (rfdFirstDay averageRFD : Member → ℚ) (member : Member) {amount : ℚ}
    (positive : 0 < ∑ m ∈ members, averageRFD m) (nonneg : 0 ≤ averageRFD member)
    (within : amount ≤ ∑ m ∈ members, averageRFD m) :
    share members averageRFD amount member ≤ lossAllocationCap rfdFirstDay averageRFD member := by
  unfold share lossAllocationCap
  refine le_trans ?_ (le_max_right _ _)
  rw [div_le_iff₀ positive]
  calc amount * averageRFD member ≤ (∑ m ∈ members, averageRFD m) * averageRFD member :=
        mul_le_mul_of_nonneg_right within nonneg
    _ = averageRFD member * ∑ m ∈ members, averageRFD m := mul_comm _ _

theorem average_le_round_cap (members : Finset Member) (rfdFirstDay averageRFD : Member → ℚ) :
    ∑ m ∈ members, averageRFD m ≤ roundCap members rfdFirstDay averageRFD :=
  Finset.sum_le_sum fun _ _ => le_max_right _ _

/-! ## Rounds -/

/-- What remains after `k` rounds, each allocating up to the round cap. -/
def remaining (loss cap : ℚ) : ℕ → ℚ
  | 0 => loss
  | k + 1 => remaining loss cap k - min (remaining loss cap k) cap

theorem remaining_after_rounds {loss cap : ℚ} (lossNonneg : 0 ≤ loss) (capNonneg : 0 ≤ cap) (k : ℕ) :
    remaining loss cap k = max 0 (loss - k * cap) := by
  induction k with
  | zero => simp [remaining, lossNonneg]
  | succ k ih =>
    simp only [remaining, ih]
    push_cast
    rcases le_total (loss - k * cap) 0 with h | h
    · rw [max_eq_left h, max_eq_left (by linarith)]
      simp [min_eq_left capNonneg]
    · rw [max_eq_right h]
      rcases le_total (loss - k * cap) cap with g | g
      · rw [min_eq_left g, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right g, max_eq_right (by linarith)]
        ring

/-- With a positive round cap, finitely many rounds allocate every loss. -/
theorem rounds_finish {loss cap : ℚ} (lossNonneg : 0 ≤ loss) (capPositive : 0 < cap) :
    ∃ k, remaining loss cap k = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (loss / cap)
  refine ⟨k, ?_⟩
  rw [remaining_after_rounds lossNonneg capPositive.le, max_eq_left]
  rw [div_lt_iff₀ capPositive] at hk
  linarith

/-- A withdrawing Member's aggregate obligation is limited to its cap. -/
def withdrawnObligation (allocated cap : ℚ) : ℚ := min allocated cap

theorem withdrawn_within_cap (allocated cap : ℚ) : withdrawnObligation allocated cap ≤ cap :=
  min_le_right _ _

/-! ## Collection on the universal ledger -/

open MarketMath.Core MarketMath.US.NSCC.CNSAllocation

variable {Asset : Type*} [DecidableEq Asset] [DecidableEq Member]

/-- Each Member pays its share in cash to NSCC. -/
noncomputable def collection (cash : Asset) (nscc : Member) (members : Finset Member)
    (averageRFD : Member → ℚ) (amount : ℚ) : Positions Member Asset ℚ :=
  cnsMovement cash nscc (members.toList.map fun m => (m, share members averageRFD amount m)) []

omit [DecidableEq Member] in
theorem collection_balanced (cash : Asset) (nscc : Member) (members : Finset Member)
    (averageRFD : Member → ℚ) (amount : ℚ) :
    collection cash nscc members averageRFD amount ∈ Positions.balanced :=
  cns_movement_balanced _ _ _ _

/-- NSCC receives exactly the round's amount. -/
theorem collection_covers (cash : Asset) (nscc : Member) (members : Finset Member)
    (averageRFD : Member → ℚ) (amount : ℚ) (notMember : nscc ∉ members)
    (positive : 0 < ∑ m ∈ members, averageRFD m) :
    collection cash nscc members averageRFD amount cash nscc = amount := by
  unfold collection
  rw [nscc_position]
  · simp only [List.map_map, List.map_nil, List.sum_nil, sub_zero]
    rw [show ((fun x : Member × ℚ => x.2) ∘ fun m => (m, share members averageRFD amount m)) =
      share members averageRFD amount from rfl, Finset.sum_map_toList]
    exact shares_sum members averageRFD amount positive
  · intro r mem
    obtain ⟨m, inMembers, rfl⟩ := List.mem_map.mp mem
    intro same
    exact notMember (same ▸ Finset.mem_toList.mp inMembers)
  · intro d mem
    cases mem

end MarketMath.US.NSCC.LossAllocation
