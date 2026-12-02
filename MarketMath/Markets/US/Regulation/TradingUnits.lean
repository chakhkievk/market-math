import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import MarketMath.Time.BusinessDays

/-! Selected clauses of Regulation NMS Rules 600(b)(93) and 612.
Round-lot averages, spread measurements and actual calendars are typed evidence. -/

namespace MarketMath.US.RegNMS

inductive RoundLot | shares100 | shares40 | shares10 | share1
  deriving DecidableEq

def RoundLot.shares : RoundLot → Nat
  | .shares100 => 100
  | .shares40 => 40
  | .shares10 => 10
  | .share1 => 1

theorem round_lot_positive (lot : RoundLot) : 0 < lot.shares := by
  cases lot <;> decide

/-- Literal decimal boundaries of Rule 600(b)(93)(i). The input is the
applicable measured average at the precision established by the adapter. -/
def lotFromAverage (price : Rat) : Option RoundLot :=
  if price ≤ 250 then some .shares100
  else if 25001 / 100 ≤ price ∧ price ≤ 1000 then some .shares40
  else if 100001 / 100 ≤ price ∧ price ≤ 10000 then some .shares10
  else if 1000001 / 100 ≤ price then some .share1
  else none

inductive LotBasis | newNMSStock | previousEvaluation (averageClose : Rat)

def LotBasis.assigned : LotBasis → Option RoundLot
  | .newNMSStock => some .shares100
  | .previousEvaluation average => lotFromAverage average

theorem lot_assignment_unique {basis : LotBasis} {left right : RoundLot}
    (l : basis.assigned = some left) (r : basis.assigned = some right) : left = right :=
  Option.some.inj (l.symm.trans r)

inductive AnnualEvaluation | spring | autumn
  deriving DecidableEq

def AnnualEvaluation.closeEvaluationMonth : AnnualEvaluation → Nat
  | .spring => 3
  | .autumn => 9

def AnnualEvaluation.spreadEvaluationMonths : AnnualEvaluation → List Nat
  | .spring => [1, 2, 3]
  | .autumn => [7, 8, 9]

def AnnualEvaluation.operativeStartMonth : AnnualEvaluation → Nat
  | .spring => 5
  | .autumn => 11

def AnnualEvaluation.operativeEndMonth : AnnualEvaluation → Nat
  | .spring => 10
  | .autumn => 4

def AnnualEvaluation.operativeEndYear (evaluation : AnnualEvaluation) (evaluationYear : Nat) : Nat :=
  match evaluation with
  | .spring => evaluationYear
  | .autumn => evaluationYear + 1

structure RegulatoryCalendar (Day : Type*) where
  year : Day → Nat
  month : Day → Nat
  businessDay : Day → Prop

variable {Day : Type*} [LinearOrder Day]

def RegulatoryCalendar.inMonth (calendar : RegulatoryCalendar Day) (year month : Nat)
    (day : Day) : Prop :=
  calendar.year day = year ∧ calendar.month day = month

def RegulatoryCalendar.firstBusinessDay (calendar : RegulatoryCalendar Day) (year month : Nat)
    (day : Day) : Prop :=
  calendar.inMonth year month day ∧ calendar.businessDay day ∧
    ∀ other, calendar.inMonth year month other → calendar.businessDay other → day ≤ other

def RegulatoryCalendar.lastBusinessDay (calendar : RegulatoryCalendar Day) (year month : Nat)
    (day : Day) : Prop :=
  calendar.inMonth year month day ∧ calendar.businessDay day ∧
    ∀ other, calendar.inMonth year month other → calendar.businessDay other → other ≤ day

theorem first_business_day_of_month_unique {calendar : RegulatoryCalendar Day}
    {year month : Nat} {left right : Day}
    (l : calendar.firstBusinessDay year month left) (r : calendar.firstBusinessDay year month right) :
    left = right :=
  le_antisymm (l.2.2 right r.1 r.2.1) (r.2.2 left l.1 l.2.1)

def AnnualEvaluation.operativeOn (evaluation : AnnualEvaluation) (calendar : RegulatoryCalendar Day)
    (evaluationYear : Nat) (day : Day) : Prop :=
  ∃ start finish,
    calendar.firstBusinessDay evaluationYear evaluation.operativeStartMonth start ∧
    calendar.lastBusinessDay (evaluation.operativeEndYear evaluationYear)
      evaluation.operativeEndMonth finish ∧ start ≤ day ∧ day ≤ finish

inductive RoundLotAssignment (Day : Type*)
  | evaluated (evaluation : AnnualEvaluation) (evaluationYear : Nat) (averageClose : Rat)
  | newStock (evaluation : AnnualEvaluation) (evaluationYear : Nat) (becameNMSStockOn : Day)

def RoundLotAssignment.applies (assignment : RoundLotAssignment Day)
    (calendar : RegulatoryCalendar Day) (day : Day) (lot : RoundLot) : Prop :=
  match assignment with
  | .evaluated evaluation evaluationYear averageClose =>
      evaluation.operativeOn calendar evaluationYear day ∧
      (LotBasis.previousEvaluation averageClose).assigned = some lot
  | .newStock evaluation evaluationYear first =>
      evaluation.operativeOn calendar evaluationYear first ∧ first ≤ day ∧
      evaluation.operativeOn calendar evaluationYear day ∧ LotBasis.newNMSStock.assigned = some lot

theorem newly_nms_stock_uses_one_hundred_share_lot {calendar : RegulatoryCalendar Day}
    {evaluation : AnnualEvaluation} {year : Nat} {first day : Day} {lot : RoundLot}
    (assigned : (RoundLotAssignment.newStock evaluation year first).applies calendar day lot) :
    lot = .shares100 :=
  (Option.some.inj assigned.2.2.2).symm

inductive TickSchedule
  | beforeAmendment
  | amendedNewNMSStock
  | amendedMeasured (weightedAverageQuotedSpread : Rat)

def TickSchedule.aboveDollar : TickSchedule → Rat
  | .beforeAmendment | .amendedNewNMSStock => 1 / 100
  | .amendedMeasured spread => if spread ≤ 15 / 1000 then 5 / 1000 else 1 / 100

def TickSchedule.increment (schedule : TickSchedule) (price : Rat) : Rat :=
  if 1 ≤ price then schedule.aboveDollar else 1 / 10000

theorem increment_below_dollar {schedule : TickSchedule} {price : Rat} (below : price < 1) :
    schedule.increment price = 1 / 10000 := by
  simp [TickSchedule.increment, not_le_of_gt below]

theorem penny_schedule_at_or_above_dollar {price : Rat} (atLeast : 1 ≤ price) :
    TickSchedule.increment .beforeAmendment price = 1 / 100 := by
  simp [TickSchedule.increment, atLeast, TickSchedule.aboveDollar]

theorem amended_half_cent_at_spread_threshold {price spread : Rat}
    (atLeast : 1 ≤ price) (narrow : spread ≤ 15 / 1000) :
    TickSchedule.increment (.amendedMeasured spread) price = 5 / 1000 := by
  simp [TickSchedule.increment, atLeast, TickSchedule.aboveDollar, narrow]

theorem tick_increment_positive (schedule : TickSchedule) (price : Rat) :
    0 < schedule.increment price := by
  unfold TickSchedule.increment
  split
  · cases schedule with
    | beforeAmendment | amendedNewNMSStock => decide +kernel
    | amendedMeasured spread =>
      by_cases narrow : spread ≤ (15 / 1000 : Rat)
      · simp only [TickSchedule.aboveDollar, ite_eq_left narrow]
        decide +kernel
      · simp only [TickSchedule.aboveDollar, ite_eq_right narrow]
        decide +kernel
  · decide +kernel

/-- Rule 612 regulates acceptance, display and ranking of these prices.
The execution-price domain is governed by its own clauses. -/
def TickSchedule.onPriceGrid (schedule : TickSchedule) (price : Rat) : Prop :=
  ∃ units : Int, price = (units : Rat) * schedule.increment price

def TickSchedule.entryDisplayOrRankClears (schedule : TickSchedule)
    (coveredActor coveredNMSInterest applicableCommissionExemption : Prop) (price : Rat) : Prop :=
  coveredActor → coveredNMSInterest → ¬ applicableCommissionExemption → schedule.onPriceGrid price

inductive ReliefSubject
  | accessFeeCap (isTradingCenter : Prop)
  | tickSize (isExchangeAssociationATSOrBrokerDealer : Prop)
  | tickIndicator (isPrimaryListingExchangeOrApplicablePlanProcessor : Prop)

def ReliefSubject.covered : ReliefSubject → Prop
  | .accessFeeCap actor | .tickSize actor | .tickIndicator actor => actor

/-- Release 34-105656. The start and continued force of this order are
case evidence. The calendar fixes its end as the first business day of
November 2027, independently of the lot-classification schedule. -/
def relief105656 (calendar : RegulatoryCalendar Day) (day : Day) (orderInForce : Prop)
    (subject : ReliefSubject) : Prop :=
  orderInForce ∧ subject.covered ∧
    ∃ deadline, calendar.firstBusinessDay 2027 11 deadline ∧ day < deadline

theorem relief_ends_at_first_business_day_november_2027 {calendar : RegulatoryCalendar Day}
    {day : Day} {inForce : Prop} {subject : ReliefSubject}
    (deadline : calendar.firstBusinessDay 2027 11 day) :
    ¬ relief105656 calendar day inForce subject := by
  intro relieved
  obtain ⟨endDay, first, before⟩ := relieved.2.2
  exact (ne_of_lt before) (first_business_day_of_month_unique deadline first)

end MarketMath.US.RegNMS
