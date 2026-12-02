import MarketMath.Markets.US.Nasdaq.Equity4.AuctionImbalance
import MarketMath.Markets.US.Regulation.LULD

/-! Equity 4 Rule 4754(b)(6)–(7), ordinary 16:00 ET schedule.
The source of the bands, auction collars and halt authorization is part of
the evidence. Specialized crosses have no ordinary midpoint tiebreak. -/

namespace MarketMath.Nasdaq.Equity4.Auction

open Rule4757

structure PriceBand where
  lower : Rat
  upper : Rat
  deriving DecidableEq

def PriceBand.ordered (band : PriceBand) : Prop := band.lower ≤ band.upper

def PriceBand.contains (band : PriceBand) (price : Rat) : Prop :=
  band.lower ≤ price ∧ price ≤ band.upper

def PriceBand.prices (band : PriceBand) : Set Rat := {p | band.contains p}

def onUniformPriceGrid (increment price : Rat) : Prop :=
  ∃ index : Int, price = (index : Rat) * increment

/-- Exact nearest-increment rounding, preferring the higher price at a tie. -/
def roundsToNearestUp (increment unrounded rounded : Rat) : Prop :=
  0 < increment ∧ onUniformPriceGrid increment rounded ∧
    ∀ other, onUniformPriceGrid increment other →
      priceDistance rounded unrounded ≤ priceDistance other unrounded ∧
      (priceDistance rounded unrounded = priceDistance other unrounded → other ≤ rounded)

theorem nearest_increment_with_ties_up_is_unique {increment unrounded left right : Rat}
    (l : roundsToNearestUp increment unrounded left)
    (r : roundsToNearestUp increment unrounded right) : left = right := by
  have compareLR := l.2.2 right r.2.1
  have compareRL := r.2.2 left l.2.1
  have distances := le_antisymm compareLR.1 compareRL.1
  exact le_antisymm (compareRL.2 distances.symm) (compareLR.2 distances)

inductive LimitPauseSide | up | down
  deriving DecidableEq

def LimitPauseSide.relevantPrice (side : LimitPauseSide) (band : PriceBand) : Rat :=
  match side with
  | .up => band.upper
  | .down => band.lower

structure LULDClosingEvidence where
  nasdaqListed : Prop
  sameSecurityNasdaqPlanPauseUnder4120 : Prop
  planPause : MarketMath.US.Regulation.LULD.Pause
  pauseInEffectAt : Rat
  extendedBefore1550 : Prop
  trigger : LimitPauseSide
  lastUpdatedAuctionCollar : Option PriceBand
  publishedAuctionCollar : Option PriceBand
  bandsAtPause : PriceBand
  lastPublishedBands : PriceBand
  threshold : Rat
  benchmarkIncrement : Rat
  ioRepriceIncrement : Rat
  applicableSettingsAndIncrements : Prop

def inSpecialClosingWindow (time : Rat) : Prop := 57000 ≤ time ∧ time < 57600

def LULDClosingEvidence.pauseStartedAt (evidence : LULDClosingEvidence) : Rat :=
  evidence.planPause.declaredAt

def LULDClosingEvidence.matchesLimitTrigger (evidence : LULDClosingEvidence) : Prop :=
  match evidence.planPause.cause with
  | .straddle _ _ _ => True
  | .limitExpiry episode =>
      (match episode.direction with
      | .up => evidence.trigger = .up
      | .down => evidence.trigger = .down) ∧
      evidence.bandsAtPause.lower = episode.trigger.lowerBand ∧
      evidence.bandsAtPause.upper = episode.trigger.upperBand

def LULDClosingEvidence.admitted (evidence : LULDClosingEvidence) : Prop :=
  evidence.nasdaqListed ∧ evidence.sameSecurityNasdaqPlanPauseUnder4120 ∧
    evidence.planPause.valid ∧ evidence.planPause.hours.closesAt = 57600 ∧
    evidence.planPause.inForceAt evidence.pauseInEffectAt ∧
    evidence.planPause.hours.inFinalTenMinutes evidence.pauseInEffectAt ∧
    evidence.matchesLimitTrigger ∧ evidence.applicableSettingsAndIncrements ∧ 0 < evidence.ioRepriceIncrement

theorem luld_cross_admission_requires_plan_closing_attempt {evidence : LULDClosingEvidence}
    (admitted : evidence.admitted) : evidence.planPause.requiresClosingAttempt := by
  obtain ⟨_, _, valid, _, active, late, _, _, _⟩ := admitted
  exact ⟨valid, evidence.pauseInEffectAt, active, late⟩

theorem luld_cross_admission_requires_ordinary_1550_window {evidence : LULDClosingEvidence}
    (admitted : evidence.admitted) : inSpecialClosingWindow evidence.pauseInEffectAt := by
  obtain ⟨_, _, _, closes, _, late, _, _, _⟩ := admitted
  have starts := late.2
  rw [closes] at starts
  have boundary : (57600 : Rat) - 600 = 57000 := by decide +kernel
  rw [boundary] at starts
  have ends := late.1.2
  rw [closes] at ends
  exact ⟨starts, ends⟩

def LULDClosingEvidence.benchmarkBasis (evidence : LULDClosingEvidence) (basis : PriceBand) : Prop :=
  (57000 ≤ evidence.pauseStartedAt ∧ basis = evidence.bandsAtPause) ∨
  (evidence.pauseStartedAt < 57000 ∧ evidence.extendedBefore1550 ∧
    evidence.lastUpdatedAuctionCollar = some basis) ∨
  (evidence.pauseStartedAt < 57000 ∧ ¬ evidence.extendedBefore1550 ∧
    evidence.publishedAuctionCollar = some basis)

def LULDClosingEvidence.benchmarkPrices (evidence : LULDClosingEvidence) (band : PriceBand) : Prop :=
  0 ≤ evidence.threshold ∧ band.ordered ∧
    ∃ basis, evidence.benchmarkBasis basis ∧ basis.ordered ∧
      match evidence.trigger with
      | .up => band.lower = basis.lower ∧
          roundsToNearestUp evidence.benchmarkIncrement (basis.upper + evidence.threshold) band.upper
      | .down => band.upper = basis.upper ∧
          roundsToNearestUp evidence.benchmarkIncrement (basis.lower - evidence.threshold) band.lower

theorem late_pause_basis_uses_trigger_bands {evidence : LULDClosingEvidence} {basis : PriceBand}
    (late : 57000 ≤ evidence.pauseStartedAt) (usesBasis : evidence.benchmarkBasis basis) :
    basis = evidence.bandsAtPause := by
  rcases usesBasis with exactBand | earlyExtended | earlyOrdinary
  · exact exactBand.2
  · exact (not_lt_of_ge late earlyExtended.1).elim
  · exact (not_lt_of_ge late earlyOrdinary.1).elim

inductive HybridHaltReason
  | subparagraphB1Bi | subparagraphB1Bii | subparagraphB1Bv | subparagraphB1Bvi
  | subparagraphB1Ci | subparagraphB1Civ | subparagraphB1Cv
  | subparagraphC1A | subparagraphC1C

structure HybridClosingEvidence where
  nasdaqListed : Prop
  haltReason : HybridHaltReason
  observedHaltMatchesReason : Prop
  displayOnlyBeganAt : Rat
  haltStartedAt : Rat
  haltInEffectAt : Rat
  initialAuctionReference : Rat
  latestPublishedAuctionCollar : PriceBand
  thresholdFraction : Rat
  ioRepriceIncrement : Rat
  applicableSettingsAndIncrement : Prop

def HybridClosingEvidence.admitted (evidence : HybridClosingEvidence) : Prop :=
  evidence.nasdaqListed ∧ evidence.observedHaltMatchesReason ∧
    evidence.haltStartedAt ≤ evidence.displayOnlyBeganAt ∧ evidence.displayOnlyBeganAt < 57600 ∧
    evidence.haltStartedAt ≤ evidence.haltInEffectAt ∧ inSpecialClosingWindow evidence.haltInEffectAt ∧
    evidence.applicableSettingsAndIncrement ∧ 0 < evidence.ioRepriceIncrement

def hybridThresholdExtension (reference fraction : Rat) : Rat :=
  max (if 1 < reference then 1 else 1 / 2) (fraction * reference)

def HybridClosingEvidence.thresholdPrices (evidence : HybridClosingEvidence) : PriceBand :=
  let delta := hybridThresholdExtension evidence.initialAuctionReference evidence.thresholdFraction
  ⟨evidence.latestPublishedAuctionCollar.lower - delta,
    evidence.latestPublishedAuctionCollar.upper + delta⟩

theorem hybrid_at_one_dollar_uses_half_dollar_floor (fraction : Rat) :
    hybridThresholdExtension 1 fraction = max (1 / 2) fraction := by
  simp [hybridThresholdExtension]

def luldLateLOCEligible (pauseBegan : Rat) (firstReference secondReference : Prop) : Prop :=
  (57000 < pauseBegan ∧ pauseBegan ≤ 57300 ∧ firstReference) ∨
    (57300 < pauseBegan ∧ (firstReference ∨ secondReference))

theorem luld_pause_at_or_before_1550_excludes_late_loc {pauseBegan : Rat}
    {firstReference secondReference : Prop} (early : pauseBegan ≤ 57000) :
    ¬ luldLateLOCEligible pauseBegan firstReference secondReference := by
  rintro (before | after)
  · exact not_lt_of_ge early before.1
  · have cutoff : (57000 : Rat) ≤ 57300 := by decide +kernel
    exact not_lt_of_ge (early.trans cutoff) after.1

theorem luld_pause_at_1555_requires_first_reference {firstReference secondReference : Prop}
    (eligible : luldLateLOCEligible 57300 firstReference secondReference) : firstReference := by
  rcases eligible with firstWindow | after1555
  · exact firstWindow.2.2
  · exact (lt_irrefl _ after1555.1).elim

def hybridLateLOCEligible (haltBegan : Rat) : Prop := 57000 < haltBegan

inductive SpecialClosingContext
  | luld (evidence : LULDClosingEvidence)
  | hybrid (evidence : HybridClosingEvidence)

def SpecialClosingContext.cross : SpecialClosingContext → Cross
  | .luld _ => .luldClosing
  | .hybrid _ => .hybridClosing

def SpecialClosingContext.admitted : SpecialClosingContext → Prop
  | .luld evidence => evidence.admitted
  | .hybrid evidence => evidence.admitted

def SpecialClosingContext.bounds (context : SpecialClosingContext) (band : PriceBand) : Prop :=
  match context with
  | .luld evidence => evidence.benchmarkPrices band
  | .hybrid evidence => band = evidence.thresholdPrices ∧ band.ordered

def imbalanceOrderSelectionPrice (side : Side) (anchor increment : Rat) : Rat :=
  match side with
  | .buy => anchor - increment
  | .sell => anchor + increment

def SpecialClosingContext.ioSelectionPrice (context : SpecialClosingContext) (side : Side) : Rat :=
  match context with
  | .luld evidence => imbalanceOrderSelectionPrice side
      (evidence.trigger.relevantPrice evidence.bandsAtPause) evidence.ioRepriceIncrement
  | .hybrid evidence => imbalanceOrderSelectionPrice side
      evidence.initialAuctionReference evidence.ioRepriceIncrement

structure LateLOCEntry where
  enteredAt : Rat
  firstNOIIAfter1555At : Rat
  firstNOIIPrecedesEntry : Prop
  firstReference : Option Rat
  secondReference : Option Rat

def LateLOCEntry.isLate (entry : LateLOCEntry) : Prop :=
  57300 ≤ entry.firstNOIIAfter1555At ∧ entry.firstNOIIAfter1555At ≤ entry.enteredAt ∧
    entry.firstNOIIPrecedesEntry ∧ entry.enteredAt < 57480

def SpecialClosingContext.allowsLateLOC (context : SpecialClosingContext) (entry : LateLOCEntry) : Prop :=
  entry.isLate ∧ match context with
  | .luld evidence => luldLateLOCEligible evidence.pauseStartedAt
      entry.firstReference.isSome entry.secondReference.isSome
  | .hybrid evidence => hybridLateLOCEligible evidence.haltStartedAt

inductive ImbalanceDirection | buy | sell | balanced

def SpecialClosingContext.balancedFallback (context : SpecialClosingContext)
    (band : PriceBand) (fallbackPrices : Set Rat) (chosen : Rat) : Prop :=
  match context with
  | .hybrid evidence => chosen = evidence.initialAuctionReference
  | .luld evidence =>
      let reference := evidence.trigger.relevantPrice evidence.lastPublishedBands
      chosen ∈ fallbackPrices ∧
        ∀ other ∈ fallbackPrices, band.contains other →
          priceDistance chosen reference ≤ priceDistance other reference

def SpecialClosingContext.fallback (context : SpecialClosingContext) (band : PriceBand)
    (fallbackPrices : Set Rat) (imbalance : ImbalanceDirection) (price : Rat) : Prop :=
  match imbalance with
  | .buy => price = band.upper
  | .sell => price = band.lower
  | .balanced => context.balancedFallback band fallbackPrices price

def SpecialClosingContext.selects (context : SpecialClosingContext) (band : PriceBand) (prices : PriceView)
    (fallbackPrices : Set Rat) (imbalance : ImbalanceDirection) (chosen : Rat) : Prop :=
  let survivors := (prices.within band.prices).residualTier
  band.contains chosen ∧
    (chosen ∈ survivors ∨
      ((∀ candidate, candidate ∉ survivors) ∧ context.fallback band fallbackPrices imbalance chosen))

theorem special_close_selected_price_stays_within_band {context : SpecialClosingContext}
    {band : PriceBand} {prices : PriceView} {fallbackPrices : Set Rat}
    {imbalance : ImbalanceDirection} {chosen : Rat}
    (selected : context.selects band prices fallbackPrices imbalance chosen) :
    band.contains chosen := selected.1

theorem buy_imbalance_without_survivor_selects_upper_bound {context : SpecialClosingContext}
    {band : PriceBand} {prices : PriceView} {fallbackPrices : Set Rat} {chosen : Rat}
    (selected : context.selects band prices fallbackPrices .buy chosen)
    (empty : ∀ price, price ∉ (prices.within band.prices).residualTier) :
    chosen = band.upper := by
  rcases selected.2 with qualified | fallback
  · exact (empty chosen qualified).elim
  · exact fallback.2

structure SpecialCloseRun (Order : Type*) where
  context : SpecialClosingContext
  conductedAt : Rat
  band : PriceBand
  forPriceSelection : MatchingView Order
  forActualExecution : MatchingView Order
  lateLOCEntry : Order → Option LateLOCEntry
  interestCountedForPriceTie : List Order
  prices : PriceView
  possibleFallbackPrices : Set Rat
  fallbackImbalance : ImbalanceDirection
  selectedPrice : Rat
  fills : List (Fill Order)

/-- Both views describe the same order universe and quantity. The documented
IO prices differ between selection and actual execution ranking. -/
def SpecialCloseRun.ioPricesAgree {Order : Type*} (run : SpecialCloseRun Order) : Prop :=
  run.forPriceSelection.available = run.forActualExecution.available ∧
    ∀ order,
      let selection := run.forPriceSelection.interest order
      let execution := run.forActualExecution.interest order
      selection.side = execution.side ∧ selection.classification = execution.classification ∧
      (selection.eligibleForCross ↔ execution.eligibleForCross) ∧
      (selection.classification = .closingImbalanceOnly → selection.eligibleForCross →
        selection.effectiveLimit = some (run.context.ioSelectionPrice selection.side) ∧
        execution.effectiveLimit = some run.selectedPrice) ∧
      (selection.classification ≠ .closingImbalanceOnly →
        selection.effectiveLimit = execution.effectiveLimit)

def SpecialCloseRun.lateLOCAllowed {Order : Type*} (run : SpecialCloseRun Order) : Prop :=
  ∀ order entry, run.lateLOCEntry order = some entry →
    (run.forPriceSelection.interest order).classification = .limitOnClose →
    (run.forPriceSelection.interest order).eligibleForCross → run.context.allowsLateLOC entry

def SpecialCloseRun.valid {Order : Type*} [DecidableEq Order] (run : SpecialCloseRun Order) : Prop :=
  run.context.admitted ∧ run.conductedAt = 57600 ∧ run.context.bounds run.band ∧ run.ioPricesAgree ∧
    run.prices.agreesWithExecutable run.forPriceSelection run.context.cross ∧
    run.prices.agreesWithUnmatched run.forPriceSelection run.context.cross run.interestCountedForPriceTie ∧
    run.context.selects run.band run.prices run.possibleFallbackPrices run.fallbackImbalance run.selectedPrice ∧
    run.forActualExecution.maximizesAt run.context.cross run.selectedPrice run.fills ∧
    0 < pairedShares run.fills ∧ run.lateLOCAllowed

theorem special_close_io_execution_rank_uses_selected_price {Order : Type*} {run : SpecialCloseRun Order}
    {order : Order} (views : run.ioPricesAgree)
    (io : (run.forPriceSelection.interest order).classification = .closingImbalanceOnly)
    (eligible : (run.forPriceSelection.interest order).eligibleForCross) :
    (run.forActualExecution.interest order).effectiveLimit = some run.selectedPrice :=
  ((views.2 order).2.2.2.1 io eligible).2

inductive SpecialCloseCompletion
  | crossConcluded (conclusionAt : Rat)
  | noCross (officialClose publishedAt : Rat)

def validSpecialCloseCompletion (result : SpecialCloseCompletion)
    (crossConcluded : Option Rat) (insufficientInterest : Prop) (lastNasdaqSale : Option Rat) : Prop :=
  match result with
  | .crossConcluded time => crossConcluded = some time ∧ 57600 ≤ time
  | .noCross close publishedAt =>
      crossConcluded = none ∧ insufficientInterest ∧ lastNasdaqSale = some close ∧ 57600 ≤ publishedAt

def SpecialCloseCompletion.afterHoursStart : SpecialCloseCompletion → Rat
  | .crossConcluded time | .noCross _ time => time

theorem no_special_cross_requires_last_nasdaq_sale {price publishedAt : Rat}
    {crossConcluded lastNasdaqSale : Option Rat} {insufficientInterest : Prop}
    (result : validSpecialCloseCompletion (.noCross price publishedAt) crossConcluded
      insufficientInterest lastNasdaqSale) : lastNasdaqSale = some price := result.2.2.1

end MarketMath.Nasdaq.Equity4.Auction
