import MarketMath.Markets.US.Nasdaq.Equity4.AuctionLifecycle
import MarketMath.Time.BusinessDays

/-! Nasdaq Equity 4 Rule 4121. Index evidence and ET session instants
come from the authenticated market history. -/

namespace MarketMath.Nasdaq.Equity4.Rule4121

open Auction

inductive Level | one | two | three
  deriving DecidableEq

def Level.declinePercent : Level → Nat
  | .one => 7
  | .two => 13
  | .three => 20

def Level.indexThreshold (level : Level) (priorClose : Rat) : Rat :=
  priorClose * (100 - (level.declinePercent : Rat)) / 100

inductive Schedule | ordinary | scheduled1300Close
  deriving DecidableEq

def Schedule.regularClose : Schedule → Rat
  | .ordinary => 57600
  | .scheduled1300Close => 46800

def Schedule.lastTemporaryTrigger : Schedule → Rat
  | .ordinary => 55500
  | .scheduled1300Close => 44700

structure MarketInstant (Day : Type*) where
  day : Day
  secondET : Rat
  deriving DecidableEq

def MarketInstant.notAfter {Day : Type*} [LinearOrder Day] (before after : MarketInstant Day) : Prop :=
  before.day < after.day ∨ before.day = after.day ∧ before.secondET ≤ after.secondET

structure Trigger (Day : Type*) where
  atTime : MarketInstant Day
  level : Level
  schedule : Schedule
  previousTradingClose : Rat
  observedIndex : Rat
  officialPreviousCloseAndLevelDeclared : Prop
  dailyThresholdsPublishedBeforeOpening : Prop

def Trigger.inTriggerWindow {Day : Type*} (trigger : Trigger Day) : Prop :=
  match trigger.level with
  | .one | .two =>
      34200 < trigger.atTime.secondET ∧ trigger.atTime.secondET ≤ trigger.schedule.lastTemporaryTrigger
  | .three =>
      34200 ≤ trigger.atTime.secondET ∧ trigger.atTime.secondET ≤ trigger.schedule.regularClose

def Trigger.valid {Day : Type*} (trigger : Trigger Day) : Prop :=
  trigger.officialPreviousCloseAndLevelDeclared ∧ trigger.dailyThresholdsPublishedBeforeOpening ∧
    0 < trigger.previousTradingClose ∧
    trigger.observedIndex ≤ trigger.level.indexThreshold trigger.previousTradingClose ∧ trigger.inTriggerWindow

theorem late_temporary_decline_does_not_authorize_halt {Day : Type*} {trigger : Trigger Day}
    (temporary : trigger.level = .one ∨ trigger.level = .two)
    (late : trigger.schedule.lastTemporaryTrigger < trigger.atTime.secondET) :
    ¬ trigger.valid := by
  intro event
  have window := event.2.2.2.2
  unfold Trigger.inTriggerWindow at window
  rcases temporary with level | level <;> rw [level] at window <;> exact not_le_of_gt late window.2

theorem scheduled_trigger_cutoff_is_thirty_five_minutes_before_close (schedule : Schedule) :
    schedule.lastTemporaryTrigger + 2100 = schedule.regularClose := by
  cases schedule <;> decide +kernel

structure SessionCalendar (Day : Type*) where
  tradingDay : Day → Prop
  scheduleOf : Day → Schedule

def levelThreeCanLift {Day : Type*} [LinearOrder Day] (calendar : SessionCalendar Day)
    (trigger : Trigger Day) (time : MarketInstant Day) : Prop :=
  trigger.level = .three ∧ ∃ next, NextBusinessDay calendar.tradingDay trigger.atTime.day next ∧
    (next < time.day ∨ next = time.day ∧ 14400 ≤ time.secondET)

theorem level_three_cannot_lift_before_four_on_next_trading_day
    {Day : Type*} [LinearOrder Day] {calendar : SessionCalendar Day} {trigger : Trigger Day}
    {time : MarketInstant Day} (next : NextBusinessDay calendar.tradingDay trigger.atTime.day time.day)
    (early : time.secondET < 14400) : ¬ levelThreeCanLift calendar trigger time := by
  rintro ⟨_, nextDay, found, allowed⟩
  obtain rfl := next_business_day_unique found next
  rcases allowed with earlier | ⟨_, permitted⟩
  · exact lt_irrefl _ earlier
  · exact not_le_of_gt early permitted

structure AwayOpeningEvidence where
  primaryTradeResumedAt : Option Rat
  permissionNoticeReceivedAt : Option Rat
  noPrimaryReopenThroughoutFallbackWindow : Prop

def AwayOpeningEvidence.permits {Day : Type*} (evidence : AwayOpeningEvidence)
    (trigger : Trigger Day) (time : Rat) : Prop :=
  (trigger.level = .one ∨ trigger.level = .two) ∧ trigger.atTime.secondET + 900 ≤ time ∧
    ((∃ resumed, evidence.primaryTradeResumedAt = some resumed ∧
        trigger.atTime.secondET ≤ resumed ∧ resumed ≤ time) ∨
      (∃ noticed, evidence.permissionNoticeReceivedAt = some noticed ∧
        trigger.atTime.secondET ≤ noticed ∧ noticed ≤ time) ∨
      (trigger.atTime.secondET + 1800 ≤ time ∧ evidence.noPrimaryReopenThroughoutFallbackWindow))

theorem away_reopening_without_primary_event_requires_thirty_minutes
    {Day : Type*} {trigger : Trigger Day} {evidence : AwayOpeningEvidence} {time : Rat}
    (allowed : evidence.permits trigger time) (noResumption : evidence.primaryTradeResumedAt = none)
    (noNotice : evidence.permissionNoticeReceivedAt = none) :
    trigger.atTime.secondET + 1800 ≤ time := by
  rcases allowed.2.2 with ⟨_, found, _⟩ | ⟨_, found, _⟩ | fallback
  · rw [noResumption] at found
    cases found
  · rw [noNotice] at found
    cases found
  · exact fallback.1

structure NasdaqSale where
  secondET : Rat
  sequence : Nat
  price : Rat

def NasdaqSale.inReferenceWindow (sale : NasdaqSale) (haltTime : Rat) : Prop :=
  33300 < sale.secondET ∧ sale.secondET < haltTime

def selectsAuctionReference (tape : List NasdaqSale) (completeWindow : Prop)
    (priorNOCP : ClosingContingency.PriceReading) (haltTime selected : Rat) : Prop :=
  completeWindow ∧
    ((∃ sale ∈ tape, sale.inReferenceWindow haltTime ∧ sale.price = selected ∧
        ∀ other ∈ tape, other.inReferenceWindow haltTime → other.sequence ≤ sale.sequence) ∨
      (∀ sale ∈ tape, ¬ sale.inReferenceWindow haltTime) ∧ priorNOCP = .observed selected)

theorem known_pre_halt_sale_rules_out_prior_close_branch {tape : List NasdaqSale}
    {haltTime : Rat} {sale : NasdaqSale} (present : sale ∈ tape) (inWindow : sale.inReferenceWindow haltTime) :
    ¬ ∀ other ∈ tape, ¬ other.inReferenceWindow haltTime :=
  fun noSale => noSale sale present inWindow

/-- A midpoint tie in the nearest allowable increment needs its own
operational evidence. The clause does not select a tie direction. -/
def roundsToNearestIncrement (increment amount rounded : Rat) : Prop :=
  0 < increment ∧ onUniformPriceGrid increment rounded ∧
    ∀ other, onUniformPriceGrid increment other →
      priceDistance rounded amount ≤ priceDistance other amount

theorem exact_grid_offset_is_nearest_increment {increment price : Rat} (positive : 0 < increment)
    (onGrid : onUniformPriceGrid increment price) : roundsToNearestIncrement increment price price := by
  refine ⟨positive, onGrid, ?_⟩
  intro other _
  simp only [priceDistance, sub_self, max_self]
  rcases le_total price other with above | below
  · exact (sub_nonneg.mpr above).trans (le_max_left _ _)
  · exact (sub_nonneg.mpr below).trans (le_max_right _ _)

structure CollarBasis where
  referencePrice : Rat
  minimumIncrement : Rat
  stepWidth : Rat
  operativeIncrementObserved : Prop

def CollarBasis.valid (basis : CollarBasis) : Prop :=
  0 < basis.referencePrice ∧ 0 ≤ basis.stepWidth ∧ basis.operativeIncrementObserved ∧
    ((basis.referencePrice ≤ 3 ∧ basis.stepWidth = 3 / 20) ∨
      (3 < basis.referencePrice ∧
        roundsToNearestIncrement basis.minimumIncrement (basis.referencePrice / 20) basis.stepWidth))

def CollarBasis.initial (basis : CollarBasis) : PriceBand :=
  ⟨basis.referencePrice - basis.stepWidth, basis.referencePrice + basis.stepWidth⟩

structure Preview where
  /-- None is a certified absence of a calculated crossing price.
  An unavailable evaluation is represented outside this structure. -/
  indicativePrice : Option Rat
  unmatchedBuyMarket : Nat
  unmatchedSellMarket : Nat

def Preview.lowerImbalance (preview : Preview) (collar : PriceBand) : Prop :=
  (∃ price, preview.indicativePrice = some price ∧ price < collar.lower) ∨ 0 < preview.unmatchedSellMarket

def Preview.upperImbalance (preview : Preview) (collar : PriceBand) : Prop :=
  (∃ price, preview.indicativePrice = some price ∧ collar.upper < price) ∨ 0 < preview.unmatchedBuyMarket

def Preview.imbalance (preview : Preview) (collar : PriceBand) : Prop :=
  preview.lowerImbalance collar ∨ preview.upperImbalance collar

def Preview.widensTo (preview : Preview) (before after : PriceBand) (step : Rat) : Prop :=
  (preview.lowerImbalance before ∧ after.lower = before.lower - step ∧ after.upper = before.upper) ∨
    (preview.upperImbalance before ∧ after.upper = before.upper + step ∧ after.lower = before.lower)

theorem lower_only_extension_preserves_upper {preview : Preview} {before after : PriceBand} {step : Rat}
    (valid : preview.widensTo before after step) (upperClear : ¬ preview.upperImbalance before) :
    after.lower = before.lower - step ∧ after.upper = before.upper := by
  rcases valid with lower | upper
  · exact lower.2
  · exact (upperClear upper.1).elim

theorem clearing_price_is_inside_collar {preview : Preview} {collar : PriceBand} {price : Rat}
    (clear : ¬ preview.imbalance collar) (indicative : preview.indicativePrice = some price) :
    collar.contains price := by
  exact ⟨le_of_not_gt (fun lower => clear (Or.inl (Or.inl ⟨price, indicative, lower⟩))),
    le_of_not_gt (fun upper => clear (Or.inr (Or.inl ⟨price, indicative, upper⟩)))⟩

structure DisplayRound where
  number : Nat
  startsAt : Rat
  endsAt : Rat
  collar : PriceBand

def DisplayRound.first (haltTime : Rat) (basis : CollarBasis) : DisplayRound :=
  ⟨0, haltTime, haltTime + 900, basis.initial⟩

def DisplayRound.next (round : DisplayRound) (nextCollar : PriceBand) : DisplayRound :=
  ⟨round.number + 1, round.endsAt, round.endsAt + 300, nextCollar⟩

structure Monitoring where
  atCheck : Rat → Option Preview
  completeThrough : Rat → Prop
  /-- If both directional tests hold, validate the actual cause and direction
  from explicit operational evidence. No tie policy is inferred. -/
  simultaneousDirectionalCause : Rat → PriceBand → Prop

def DisplayRound.noEarlierClear (round : DisplayRound) (observations : Monitoring)
    (time : Rat) : Prop :=
  2 ≤ round.number → observations.completeThrough time ∧
    ∀ atTime, round.startsAt ≤ atTime → atTime < time →
      ∀ preview, observations.atCheck atTime = some preview → preview.imbalance round.collar

def DisplayRound.permitsRelease (round : DisplayRound) (observations : Monitoring)
    (time : Rat) (preview : Preview) : Prop :=
  observations.atCheck time = some preview ∧ ¬ preview.imbalance round.collar ∧
    ((round.number < 2 ∧ time = round.endsAt) ∨
      (2 ≤ round.number ∧ round.startsAt ≤ time ∧ time ≤ round.endsAt)) ∧
    round.noEarlierClear observations time

theorem release_cannot_ignore_earlier_clear_in_additional_round
    {round : DisplayRound} {observations : Monitoring} {earlier later : Rat} {preview prior : Preview}
    (period : 2 ≤ round.number) (started : round.startsAt ≤ earlier) (before : earlier < later)
    (looked : observations.atCheck earlier = some prior) (clear : ¬ prior.imbalance round.collar) :
    ¬ round.permitsRelease observations later preview :=
  fun release => clear ((release.2.2.2 period).2 earlier started before prior looked)

inductive DisplayPath (basis : CollarBasis) (haltTime : Rat)
    (observations : DisplayRound → Monitoring) : DisplayRound → Prop
  | started : basis.valid → DisplayPath basis haltTime observations (.first haltTime basis)
  | extended {round : DisplayRound} {preview : Preview} {newCollar : PriceBand} :
      DisplayPath basis haltTime observations round →
      (observations round).atCheck round.endsAt = some preview →
      preview.imbalance round.collar →
      round.noEarlierClear (observations round) round.endsAt →
      preview.widensTo round.collar newCollar basis.stepWidth →
      (preview.lowerImbalance round.collar → preview.upperImbalance round.collar →
        (observations round).simultaneousDirectionalCause round.endsAt newCollar) →
      newCollar.ordered →
      DisplayPath basis haltTime observations (round.next newCollar)

theorem display_path_cannot_end_before_fifteen_minutes
    {basis : CollarBasis} {haltTime : Rat} {observations : DisplayRound → Monitoring} {round : DisplayRound}
    (path : DisplayPath basis haltTime observations round) :
    haltTime + 900 ≤ round.endsAt ∧ (0 < round.number → haltTime + 900 ≤ round.startsAt) := by
  induction path with
  | started _ =>
      exact ⟨le_rfl, fun impossible => (Nat.lt_irrefl 0 impossible).elim⟩
  | @extended round _ _ _ _ _ _ _ _ _ previous =>
      refine ⟨previous.1.trans ?_, fun _ => previous.1⟩
      exact le_add_of_nonneg_right (by decide)

def levelTwoResetsLevelOneCollar {Day : Type*} (original next : Trigger Day)
    (securityStillOnLevelOneHalt : Prop) (basis : CollarBasis) (recalculated : PriceBand) : Prop :=
  original.level = .one ∧ next.level = .two ∧ securityStillOnLevelOneHalt ∧ basis.valid ∧
    recalculated = basis.initial

def imbalanceIndicatorDue (haltStarted : Rat) (elapsedSeconds : Nat) (resumedAt time : Rat) : Prop :=
  time = haltStarted + (elapsedSeconds : Rat) ∧ time ≤ resumedAt

inductive LevelThreeClosingPrice | fromLastNasdaqSale (price : Rat) | noPublication
  deriving DecidableEq

def levelThreeClosingPrice (lastNasdaqSale : ClosingContingency.PriceReading) :
    Option LevelThreeClosingPrice :=
  match lastNasdaqSale with
  | .unobserved => none
  | .absent => some .noPublication
  | .observed price => some (.fromLastNasdaqSale price)

inductive TestCapability | receiveHalt | receiveResume | processHaltMarketData | submitUsualOrders

inductive AttestedOutcome
  | canPerform
  | attemptedButFailed (knownReason : Option String)

structure TestAttestation (Member Day : Type*) where
  member : Member
  day : Day
  industryWideTest : Prop
  disclosedToNasdaq : Prop
  outcome : TestCapability → Option AttestedOutcome

def TestAttestation.satisfies {Member Day : Type*} (attestation : TestAttestation Member Day)
    (withinApplicableYear : Day → Prop) : Prop :=
  withinApplicableYear attestation.day ∧ attestation.industryWideTest ∧
    attestation.disclosedToNasdaq ∧ ∀ capability, (attestation.outcome capability).isSome

structure AnnualTesting (Member Day : Type*) where
  designatedUnderGeneral2 : Member → Prop
  withinApplicableYear : Day → Prop
  exchangeParticipatedInAllIndustryTests : Prop
  attestations : Set (TestAttestation Member Day)

def AnnualTesting.compliant {Member Day : Type*} (testing : AnnualTesting Member Day) : Prop :=
  testing.exchangeParticipatedInAllIndustryTests ∧
    ∀ member, testing.designatedUnderGeneral2 member → ∃ attestation ∈ testing.attestations,
      attestation.member = member ∧ attestation.satisfies testing.withinApplicableYear

def declineRequiresReview (priorClose observed : Rat) : Prop :=
  0 < priorClose ∧ 5 * priorClose < 100 * (priorClose - observed)

def reviewRequired (priorClose observed : Rat) (sroReopeningChange : Prop) : Prop :=
  declineRequiresReview priorClose observed ∨ sroReopeningChange

def haltReviewSatisfied {Day : Type*} (trigger : Trigger Day) (reportGivenOn : Day)
    (withinSixCalendarMonths : Day → Day → Prop)
    (workingGroupReviewed reportHasAnalysisAndRecommendations providedToSEC : Prop) : Prop :=
  trigger.valid → workingGroupReviewed ∧ reportHasAnalysisAndRecommendations ∧
    providedToSEC ∧ withinSixCalendarMonths trigger.atTime.day reportGivenOn

def structuralReviewSatisfied (priorClose observed : Rat)
    (sroReopeningChange reviewedAndConsideredChanges recommendsChange
     reportHasAnalysisAndRecommendations providedToSEC : Prop) : Prop :=
  reviewRequired priorClose observed sroReopeningChange → reviewedAndConsideredChanges ∧
    (recommendsChange → reportHasAnalysisAndRecommendations ∧ providedToSEC)

end MarketMath.Nasdaq.Equity4.Rule4121
