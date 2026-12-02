import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-! LULD Plan §§VI(B), VII. This is the regular-hours pause contract.
Best quotes, quote clearance, publisher provenance and session times come
from the certified same-security event history. Time is in seconds. -/

namespace MarketMath.US.Regulation.LULD

structure QuoteObservation where
  lowerBand : Rat
  upperBand : Rat
  bestBid : Option Rat
  bestOffer : Option Rat

inductive Direction | up | down

def QuoteObservation.entersLimitState (quote : QuoteObservation) (direction : Direction) : Prop :=
  quote.lowerBand ≤ quote.upperBand ∧
    match direction with
    | .up => quote.bestBid = some quote.upperBand ∧
        ∀ offer, quote.bestOffer = some offer → quote.upperBand ≤ offer
    | .down => quote.bestOffer = some quote.lowerBand ∧
        ∀ bid, quote.bestBid = some bid → bid ≤ quote.lowerBand

def QuoteObservation.isStraddle (quote : QuoteObservation) : Prop :=
  quote.lowerBand ≤ quote.upperBand ∧
    ¬ quote.entersLimitState .up ∧ ¬ quote.entersLimitState .down ∧
    ((∃ bid, quote.bestBid = some bid ∧ bid < quote.lowerBand) ∨
      ∃ offer, quote.bestOffer = some offer ∧ quote.upperBand < offer)

structure RegularHours where
  opensAt : Rat
  closesAt : Rat

def RegularHours.contains (hours : RegularHours) (time : Rat) : Prop :=
  hours.opensAt ≤ time ∧ time < hours.closesAt

def RegularHours.inFinalTenMinutes (hours : RegularHours) (time : Rat) : Prop :=
  hours.contains time ∧ hours.closesAt - 600 ≤ time

structure LimitEpisode where
  enteredAt : Rat
  trigger : QuoteObservation
  direction : Direction
  /-- First complete execution or cancellation of the size of all Limit State
  Quotations. An absent value requires coverage through the 15-second deadline. -/
  firstClearance : Option Rat

def LimitEpisode.clearedInTime (episode : LimitEpisode) : Prop :=
  ∃ time, episode.firstClearance = some time ∧
    episode.enteredAt ≤ time ∧ time ≤ episode.enteredAt + 15

def LimitEpisode.requiresPauseAt (episode : LimitEpisode) (hours : RegularHours)
    (time : Rat) : Prop :=
  episode.trigger.entersLimitState episode.direction ∧ hours.contains episode.enteredAt ∧
    hours.contains time ∧ episode.enteredAt + 15 ≤ time ∧ ¬ episode.clearedInTime

theorem limit_clearance_at_deadline_precludes_expiry {episode : LimitEpisode}
    {hours : RegularHours} {time : Rat}
    (cleared : episode.firstClearance = some (episode.enteredAt + 15)) :
    ¬ episode.requiresPauseAt hours time := by
  intro expiry
  have startsBeforeDeadline : episode.enteredAt ≤ episode.enteredAt + 15 :=
    le_add_of_nonneg_right (by decide)
  exact expiry.2.2.2.2 ⟨_, cleared, startsBeforeDeadline, le_rfl⟩

inductive PauseCause
  | limitExpiry (episode : LimitEpisode)
  | straddle (quote : QuoteObservation) (extraordinaryDeviation assessedUnderPublishedPolicies : Prop)

def PauseCause.authorizes (cause : PauseCause) (hours : RegularHours) (time : Rat) : Prop :=
  match cause with
  | .limitExpiry episode => episode.requiresPauseAt hours time
  | .straddle quote deviation assessment =>
      hours.contains time ∧ quote.isStraddle ∧ deviation ∧ assessment

inductive PauseEnd
  | certifiedInForceThrough (time : Rat)
  | endedAt (time : Rat)

structure Pause where
  hours : RegularHours
  cause : PauseCause
  declaredAt : Rat
  ending : PauseEnd
  primaryListingExchangeDeclared : Prop
  processorNotified : Prop

def Pause.valid (pause : Pause) : Prop :=
  pause.primaryListingExchangeDeclared ∧ pause.processorNotified ∧
    pause.cause.authorizes pause.hours pause.declaredAt

def Pause.inForceAt (pause : Pause) (time : Rat) : Prop :=
  pause.declaredAt ≤ time ∧
    match pause.ending with
    | .certifiedInForceThrough through => time ≤ through
    | .endedAt ended => time < ended

def Pause.requiresClosingAttempt (pause : Pause) : Prop :=
  pause.valid ∧ ∃ time, pause.inForceAt time ∧ pause.hours.inFinalTenMinutes time

def Pause.reachedFinalWindowBy (pause : Pause) (time : Rat) : Prop :=
  ∃ observed ≤ time, pause.inForceAt observed ∧ pause.hours.inFinalTenMinutes observed

def Pause.reopeningAttemptDue (pause : Pause) (regulatoryHaltDeclared : Prop) (time : Rat) : Prop :=
  pause.valid ∧ pause.inForceAt time ∧ pause.hours.contains time ∧
    time = pause.declaredAt + 300 ∧ ¬ regulatoryHaltDeclared ∧ ¬ pause.reachedFinalWindowBy time

def Pause.allowsTradesWhileInForce (pause : Pause) (time : Rat) (traded : Prop) : Prop :=
  pause.inForceAt time → ¬ traded

theorem in_force_pause_prohibits_trade {pause : Pause} {time : Rat} {traded : Prop}
    (compliant : pause.allowsTradesWhileInForce time traded) (active : pause.inForceAt time) :
    ¬ traded := compliant active

theorem late_pause_displaces_ordinary_reopening {pause : Pause} {halted : Prop} {time : Rat}
    (late : pause.reachedFinalWindowBy time) : ¬ pause.reopeningAttemptDue halted time := by
  intro attempt
  exact attempt.2.2.2.2.2 late

inductive ClosingTransactionReading
  | executedAt (time : Rat)
  | certifiedAbsentThrough (time : Rat)

/-- Permission under §VII(C) for successor trading. Other market rules
govern whether a particular trading center actually opens. -/
def latePauseAllowsSuccessorTrading (pause : Pause) (closing : ClosingTransactionReading)
    (time : Rat) : Prop :=
  pause.requiresClosingAttempt ∧
    match closing with
    | .executedAt executed =>
        pause.hours.closesAt ≤ executed ∧ (executed ≤ time ∨ pause.hours.closesAt + 300 ≤ time)
    | .certifiedAbsentThrough through =>
        pause.hours.closesAt + 300 ≤ through ∧ pause.hours.closesAt + 300 ≤ time

theorem late_pause_without_closing_transaction_waits_five_minutes {pause : Pause}
    {through time : Rat}
    (allowed : latePauseAllowsSuccessorTrading pause (.certifiedAbsentThrough through) time) :
    pause.hours.closesAt + 300 ≤ time := allowed.2.2

end MarketMath.US.Regulation.LULD
