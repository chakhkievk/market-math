import MarketMath.Markets.US.Nasdaq.Equity4.MarketWideCircuitBreakers
import MarketMath.Markets.US.Nasdaq.Equity4.VolatilityBook

/-! A market-wide halt and security-by-security release on the same book
as Nasdaq auctions, unit-sensitive execution and LULD. -/

namespace MarketMath.Nasdaq.Equity4.Rule4121

universe s v d i
variable {Security : Type s} {OrderId : Security → Type v} {Day : Type d}

structure Controls (Day : Type d) (Security : Type s) where
  active : Option (Trigger Day)
  /-- Securities released individually from the current Level 1 or 2 halt. -/
  individuallyReleased : Security → Prop
  previouslyTriggered : List (Day × Level)
  lastEvent : Option (MarketInstant Day)

def Controls.allowsTrading (controls : Controls Day Security) (security : Security) : Prop :=
  match controls.active with
  | none => True
  | some trigger => trigger.level ≠ .three ∧ controls.individuallyReleased security

def Controls.newHalt (controls : Controls Day Security) (trigger : Trigger Day) :
    Controls Day Security :=
  { controls with
    active := some trigger
    individuallyReleased := fun _ => False
    previouslyTriggered := (trigger.atTime.day, trigger.level) :: controls.previouslyTriggered
    lastEvent := some trigger.atTime }

def Controls.releaseSecurity (controls : Controls Day Security) (time : MarketInstant Day)
    (security : Security) : Controls Day Security :=
  { controls with
    individuallyReleased := fun candidate => candidate = security ∨ controls.individuallyReleased candidate
    lastEvent := some time }

def Controls.clearLevelThree (controls : Controls Day Security) (time : MarketInstant Day) :
    Controls Day Security :=
  { controls with active := none, individuallyReleased := fun _ => False, lastEvent := some time }

theorem newly_declared_market_halt_blocks_every_stock (controls : Controls Day Security)
    (trigger : Trigger Day) (security : Security) :
    ¬ (controls.newHalt trigger).allowsTrading security :=
  fun allowed => allowed.2

theorem a_security_release_preserves_other_stock_halts (controls : Controls Day Security)
    (time : MarketInstant Day) {reopened other : Security} (different : other ≠ reopened) :
    (controls.releaseSecurity time reopened).allowsTrading other ↔ controls.allowsTrading other := by
  unfold Controls.allowsTrading Controls.releaseSecurity
  cases controls.active <;> simp [different]

structure Book (Day : Type d) (OrderId : Security → Type v) where
  controls : Controls Day Security
  orders : Rule4120.BookState OrderId

structure DisplayEvidence where
  nasdaqSales : List NasdaqSale
  saleWindowComplete : Prop
  priorNOCP : ClosingContingency.PriceReading
  basis : CollarBasis
  observations : DisplayRound → Monitoring
  round : DisplayRound
  finalPreview : Preview

def DisplayEvidence.permits {Day : Type d} (evidence : DisplayEvidence) (trigger : Trigger Day)
    (time : MarketInstant Day) : Prop :=
  (trigger.level = .one ∨ trigger.level = .two) ∧ time.day = trigger.atTime.day ∧
    selectsAuctionReference evidence.nasdaqSales evidence.saleWindowComplete evidence.priorNOCP
      trigger.atTime.secondET evidence.basis.referencePrice ∧
    DisplayPath evidence.basis trigger.atTime.secondET evidence.observations evidence.round ∧
    evidence.round.permitsRelease (evidence.observations evidence.round) time.secondET evidence.finalPreview

theorem primary_reopening_requires_at_least_fifteen_minutes {evidence : DisplayEvidence}
    {trigger : Trigger Day} {time : MarketInstant Day} (permits : evidence.permits trigger time) :
    trigger.atTime.secondET + 900 ≤ time.secondET := by
  obtain ⟨_, _, _, path, release⟩ := permits
  have timing := display_path_cannot_end_before_fifteen_minutes path
  rcases release.2.2.1 with ⟨_, ends⟩ | ⟨laterRound, started, _⟩
  · rw [ends]
    exact timing.1
  · exact (timing.2 (Nat.lt_of_lt_of_le (by decide : 0 < 2) laterRound)).trans started

def DisplayEvidence.bindsCross {Order : Type v} [DecidableEq Order] (evidence : DisplayEvidence)
    (run : Auction.Run Order) (isMarketOrder : Order → Prop) : Prop :=
  run.context.kind = .halt ∧ evidence.finalPreview.indicativePrice = some run.selectedPrice ∧
    ∀ order, isMarketOrder order → (run.view.interest order).eligibleForCross →
      Auction.sharesAllocatedTo order run.fills = run.view.available order

structure VenueEvidence (OrderId : Security → Type v) where
  nasdaqListed : Security → Prop
  separateSecurityHalt : Security → Prop
  marketOrder : (security : Security) → OrderId security → Prop
  noHaltCrossAndOrdersIntegrated : Security → Rule4120.BookState OrderId → Rule4120.BookState OrderId → Prop
  authorityLiftsMWCBWhileIndependentlyHalted : Security → Prop
  levelThreeResumeMessagesEffective : Prop

def VenueEvidence.allowsCore (venue : VenueEvidence OrderId) (controls : Controls Day Security) :
    Rule4120.Action OrderId → Prop
  | .core (.book (.book (.execute (security := security) ..))) =>
      controls.allowsTrading security ∧ ¬ venue.separateSecurityHalt security
  | .core (.cross (security := security) _) | .core (.specialClose (security := security) _) =>
      controls.allowsTrading security ∧ ¬ venue.separateSecurityHalt security
  | _ => True

inductive Action (Day : Type d) (OrderId : Security → Type v)
  | venue (action : Rule4120.Action OrderId)
  | declare (trigger : Trigger Day)
  | reopenNasdaqCross {security : Security} (evidence : DisplayEvidence) (run : Auction.Run (OrderId security))
  | reopenNasdaqWithoutCross (security : Security) (evidence : DisplayEvidence)
  | reopenOtherListing (security : Security) (evidence : AwayOpeningEvidence)
  | releaseMWCBWhileIndependentlyHalted (security : Security)
  | liftLevelThree

variable [LinearOrder Day]

def withMarketWideCircuitBreakers {Input : Type i} [∀ security, DecidableEq (OrderId security)]
    (candidate : OpenSystem (Book Day OrderId) Input (Action Day OrderId))
    (core : OpenSystem (Rule4120.BookState OrderId) Input (Rule4120.Action OrderId))
    (calendar : SessionCalendar Day) (clock : Input → MarketInstant Day)
    (observe : Book Day OrderId → Input → VenueEvidence OrderId) :
    OpenSystem (Book Day OrderId) Input (Action Day OrderId) :=
  candidate.restrict fun before input action after =>
    let time := clock input
    let evidence := observe before input
    (∀ last, before.controls.lastEvent = some last → last.notAfter time) ∧
    match action with
    | .venue coreAction =>
        evidence.allowsCore before.controls coreAction ∧
        core.step before.orders input coreAction after.orders ∧
        after.controls = { before.controls with lastEvent := some time }
    | .declare trigger =>
        trigger.valid ∧ trigger.atTime = time ∧ calendar.tradingDay time.day ∧
        trigger.schedule = calendar.scheduleOf time.day ∧
        (time.day, trigger.level) ∉ before.controls.previouslyTriggered ∧
        (∀ outstanding, before.controls.active = some outstanding → outstanding.level ≠ .three) ∧
        after.controls = before.controls.newHalt trigger ∧ after.orders = before.orders
    | .reopenNasdaqCross (security := security) display run =>
        ∃ trigger, before.controls.active = some trigger ∧
          ¬ before.controls.individuallyReleased security ∧ evidence.nasdaqListed security ∧
          ¬ evidence.separateSecurityHalt security ∧ display.permits trigger time ∧
          display.bindsCross run (evidence.marketOrder security) ∧
          core.step before.orders input (.core (.cross run)) after.orders ∧
          after.controls = before.controls.releaseSecurity time security
    | .reopenNasdaqWithoutCross security display =>
        ∃ trigger, before.controls.active = some trigger ∧
          ¬ before.controls.individuallyReleased security ∧ evidence.nasdaqListed security ∧
          ¬ evidence.separateSecurityHalt security ∧ display.permits trigger time ∧
          display.finalPreview.indicativePrice = none ∧
          evidence.noHaltCrossAndOrdersIntegrated security before.orders after.orders ∧
          unchangedOutside before.orders.quantity after.orders.quantity {key | key.1 = security} ∧
          unchangedOutside before.orders.restingRank after.orders.restingRank {key | key.1 = security} ∧
          after.controls = before.controls.releaseSecurity time security
    | .reopenOtherListing security away =>
        ∃ trigger, before.controls.active = some trigger ∧ time.day = trigger.atTime.day ∧
          ¬ before.controls.individuallyReleased security ∧ ¬ evidence.nasdaqListed security ∧
          ¬ evidence.separateSecurityHalt security ∧ away.permits trigger time.secondET ∧
          after.controls = before.controls.releaseSecurity time security ∧ after.orders = before.orders
    | .releaseMWCBWhileIndependentlyHalted security =>
        ∃ trigger, before.controls.active = some trigger ∧
          (trigger.level = .one ∨ trigger.level = .two) ∧
          (MarketInstant.mk trigger.atTime.day (trigger.atTime.secondET + 900)).notAfter time ∧
          evidence.separateSecurityHalt security ∧ evidence.authorityLiftsMWCBWhileIndependentlyHalted security ∧
          after.controls = before.controls.releaseSecurity time security ∧ after.orders = before.orders
    | .liftLevelThree =>
        ∃ trigger, before.controls.active = some trigger ∧ levelThreeCanLift calendar trigger time ∧
          evidence.levelThreeResumeMessagesEffective ∧
          after.controls = before.controls.clearLevelThree time ∧ after.orders = before.orders

variable {Input : Type i}
variable [∀ security, DecidableEq (OrderId security)]
variable {candidate : OpenSystem (Book Day OrderId) Input (Action Day OrderId)}
variable {core : OpenSystem (Rule4120.BookState OrderId) Input (Rule4120.Action OrderId)}
variable {calendar : SessionCalendar Day} {clock : Input → MarketInstant Day}
variable {observe : Book Day OrderId → Input → VenueEvidence OrderId}
variable {before after : Book Day OrderId} {input : Input}

theorem market_halt_preserves_every_resident_order {trigger : Trigger Day}
    (step : (withMarketWideCircuitBreakers candidate core calendar clock observe).step
      before input (.declare trigger) after) :
    after.orders = before.orders ∧ ∀ security, ¬ after.controls.allowsTrading security := by
  obtain ⟨_, _, _, _, _, _, control, book⟩ := step.2.2
  exact ⟨book, fun security => control ▸ newly_declared_market_halt_blocks_every_stock before.controls trigger security⟩

theorem level_cannot_halt_twice_on_same_day {trigger : Trigger Day}
    (already : ((clock input).day, trigger.level) ∈ before.controls.previouslyTriggered) :
    ¬ (withMarketWideCircuitBreakers candidate core calendar clock observe).step
      before input (.declare trigger) after := by
  intro step
  obtain ⟨_, _, _, _, fresh, _, _, _⟩ := step.2.2
  exact fresh already

theorem ordinary_execution_is_blocked_for_unreleased_stock
    {security : Security} {incoming resting : OrderId security} {shares : Nat} {price : Rat}
    (halted : ¬ before.controls.allowsTrading security) :
    ¬ (withMarketWideCircuitBreakers candidate core calendar clock observe).step before input
      (.venue (.core (.book (.book (.execute incoming resting shares price none))))) after :=
  fun step => halted step.2.2.1.1

theorem reopening_cross_respects_initial_pause_and_preserves_core_match {security : Security}
    {display : DisplayEvidence} {run : Auction.Run (OrderId security)}
    (step : (withMarketWideCircuitBreakers candidate core calendar clock observe).step before input
      (.reopenNasdaqCross display run) after) :
    ∃ trigger, before.controls.active = some trigger ∧
      trigger.atTime.secondET + 900 ≤ (clock input).secondET ∧
      run.context.kind = .halt ∧ core.step before.orders input (.core (.cross run)) after.orders ∧
      after.controls.allowsTrading security := by
  obtain ⟨trigger, active, _, _, _, permits, bound, cross, control⟩ := step.2.2
  have level : trigger.level ≠ .three := by
    rcases permits.1 with first | second
    · rw [first]
      decide
    · rw [second]
      decide
  refine ⟨trigger, active, primary_reopening_requires_at_least_fifteen_minutes permits, bound.1, cross, ?_⟩
  rw [control]
  unfold Controls.allowsTrading Controls.releaseSecurity
  rw [active]
  exact ⟨level, Or.inl rfl⟩

end MarketMath.Nasdaq.Equity4.Rule4121
