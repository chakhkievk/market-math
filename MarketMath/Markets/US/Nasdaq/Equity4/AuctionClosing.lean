import MarketMath.Markets.US.Nasdaq.Equity4.AuctionLifecycle

/-! Equity 4 Rules 4754(b)(4) and 4755. Quote inputs to the regular-session
T-WAM run are sampled at the 116 whole seconds 15:58:00 through 15:59:55 ET.
An observed missing side and an unknown reading are distinct at ingestion. -/

namespace MarketMath.Nasdaq.Equity4.Auction

open US.RegNMS

def etpQuoteMidpoint (bid offer : Rat) : Option Rat :=
  let mid := (bid + offer) / 2
  if bid ≤ offer ∧ offer - bid ≤ mid / 10 then some mid else none

theorem crossed_quote_is_excluded_from_twam {bid offer : Rat} (crossed : offer < bid) :
    etpQuoteMidpoint bid offer = none := by
  simp [etpQuoteMidpoint, not_le_of_gt crossed]

def twamSecondsET : List Nat := (List.range 116).map (fun elapsed => 57480 + elapsed)

inductive TWAMReading
  | unobserved
  | noTwoSidedQuote
  | quote (bid offer : Rat)

def TWAMReading.midpoint : TWAMReading → Option Rat
  | .quote bid offer => etpQuoteMidpoint bid offer
  | .unobserved | .noTwoSidedQuote => none

def TWAMReading.unobservedAtSecond : TWAMReading → Bool
  | .unobserved => true
  | _ => false

def twamMidpoints (quotesAtSecond : Nat → TWAMReading) : List Rat :=
  twamSecondsET.filterMap fun time =>
    (quotesAtSecond time).midpoint

def rawTWAM (quotesAtSecond : Nat → TWAMReading) : Option Rat :=
  let midpoints := twamMidpoints quotesAtSecond
  if midpoints.isEmpty then none else
    some (midpoints.foldr (· + ·) 0 / (midpoints.length : Rat))

inductive ETPListingHistory
  | previouslyNasdaqListed (previousNOCP : Option Rat)
  | transferredToNasdaq (previousPrimaryClose : Option Rat)
  | newListing

structure ETPClosingEvidence where
  operativeLot : RoundLot
  closingExecution : Option (Rat × Nat)
  halted : Bool
  quotesAtSecond : Nat → TWAMReading
  consolidatedLastSaleBeforeFour : Option Rat
  listingHistory : ETPListingHistory

inductive ETPCloseSource
  | closingCross (price : Rat)
  | twam (exactMean : Rat)
  | consolidatedLastSale (price : Rat)
  | priorNasdaqClose (price : Rat)
  | priorListingMarketClose (price : Rat)
  | newListingNoPublication

def ETPClosingEvidence.fromLastSaleOrHistory (data : ETPClosingEvidence) : Option ETPCloseSource :=
  match data.consolidatedLastSaleBeforeFour with
  | some sale => some (.consolidatedLastSale sale)
  | none =>
    match data.listingHistory with
    | .previouslyNasdaqListed previous => previous.map .priorNasdaqClose
    | .transferredToNasdaq previous => previous.map .priorListingMarketClose
    | .newListing => some .newListingNoPublication

def ETPClosingEvidence.fromTWAMOrPriorReference (data : ETPClosingEvidence) : Option ETPCloseSource :=
  if data.halted then data.fromLastSaleOrHistory else
    if twamSecondsET.any (fun time => (data.quotesAtSecond time).unobservedAtSecond) then none else
      match rawTWAM data.quotesAtSecond with
      | some mean => some (.twam mean)
      | none => data.fromLastSaleOrHistory

/-- ETP-specific closing source selection, with the exact T-WAM mean kept
before the separately evidenced publication precision. `none` denotes a
missing reference for a prior-listing branch. -/
def ETPClosingEvidence.selectsSource (data : ETPClosingEvidence) : Option ETPCloseSource :=
  match data.closingExecution with
  | some (price, shares) =>
    if data.operativeLot.shares ≤ shares then some (.closingCross price)
    else data.fromTWAMOrPriorReference
  | none => data.fromTWAMOrPriorReference

theorem round_lot_cross_controls_etp_closing_source {data : ETPClosingEvidence}
    {price : Rat} {shares : Nat} (execution : data.closingExecution = some (price, shares))
    (atLeastLot : data.operativeLot.shares ≤ shares) :
    data.selectsSource = some (.closingCross price) := by
  simp [ETPClosingEvidence.selectsSource, execution, atLeastLot]

theorem halted_etp_without_cross_uses_eligible_last_sale {data : ETPClosingEvidence}
    {price : Rat} (noCross : data.closingExecution = none) (halted : data.halted = true)
    (sale : data.consolidatedLastSaleBeforeFour = some price) :
    data.selectsSource = some (.consolidatedLastSale price) := by
  simp [ETPClosingEvidence.selectsSource, noCross, ETPClosingEvidence.fromTWAMOrPriorReference,
    halted, ETPClosingEvidence.fromLastSaleOrHistory, sale]

def closingSaleUpdateDue (nasdaqListed : Prop) (lot : RoundLot)
    (sharesInClose : Nat) (officialClose : Rat) (consolidatedLastSale : Option Rat) : Prop :=
  nasdaqListed ∧ lot.shares ≤ sharesInClose ∧
    ∃ priorSale, consolidatedLastSale = some priorSale ∧ officialClose ≠ priorSale

def closingSaleUpdateTime (closeAt publishedAt : Rat) : Prop :=
  publishedAt = closeAt + 900

theorem less_than_round_lot_cannot_trigger_closing_sale_update {listed : Prop} {lot : RoundLot}
    {shares : Nat} {close : Rat} {prior : Option Rat} (below : shares < lot.shares) :
    ¬ closingSaleUpdateDue listed lot shares close prior :=
  fun due => (not_le_of_gt below) due.2.1

end MarketMath.Nasdaq.Equity4.Auction

namespace MarketMath.Nasdaq.Equity4.ExtendedClose

inductive EligibleClass | etc | eligibleLOC

structure SessionEvidence where
  nasdaqListed : Prop
  closingCrossExecuted : Prop
  contingencyProceduresInvoked : Prop
  officialCloseFromCross : Rat
  crossConcludedAt : Rat
  earlyClose : Bool

def SessionEvidence.endsAt (session : SessionEvidence) : Rat :=
  if session.earlyClose then 47100 else 57900

def SessionEvidence.activeAt (session : SessionEvidence) (time : Rat) : Prop :=
  session.nasdaqListed ∧ session.closingCrossExecuted ∧ ¬ session.contingencyProceduresInvoked ∧
    session.crossConcludedAt ≤ time ∧ time < session.endsAt

def awayTolerance (close : Rat) : Rat := max (close / 200) (1 / 100)

structure QuoteEvidence where
  localBid : Option Rat
  localOffer : Option Rat
  awayBid : Option Rat
  awayOffer : Option Rat
  awayLastSale : Option Rat

def QuoteEvidence.localBlocks (quotes : QuoteEvidence) (close : Rat) : Prop :=
  (∃ bid, quotes.localBid = some bid ∧ close < bid) ∨
    (∃ offer, quotes.localOffer = some offer ∧ offer < close)

def QuoteEvidence.awayBlocks (quotes : QuoteEvidence) (close : Rat) : Prop :=
  let gap := awayTolerance close
  (∃ bid, quotes.awayBid = some bid ∧ close + gap < bid) ∨
    (∃ offer, quotes.awayOffer = some offer ∧ offer < close - gap) ∨
    (∃ sale, quotes.awayLastSale = some sale ∧ (close + gap < sale ∨ sale < close - gap))

def QuoteEvidence.suspends (quotes : QuoteEvidence) (close : Rat) : Prop :=
  quotes.localBlocks close ∨ quotes.awayBlocks close

def executionAllowed (session : SessionEvidence) (quotes : QuoteEvidence)
    (time price : Rat) (_buy _sell : EligibleClass) : Prop :=
  session.activeAt time ∧ ¬ quotes.suspends session.officialCloseFromCross ∧
    price = session.officialCloseFromCross

theorem extended_close_execution_uses_official_price {session : SessionEvidence} {quotes : QuoteEvidence}
    {time price : Rat} {buy sell : EligibleClass} (allowed : executionAllowed session quotes time price buy sell) :
    price = session.officialCloseFromCross := allowed.2.2

theorem continuous_bid_above_close_suspends {quotes : QuoteEvidence} {bid close : Rat}
    (present : quotes.localBid = some bid) (higher : close < bid) : quotes.suspends close :=
  Or.inl (Or.inl ⟨bid, present, higher⟩)

theorem extended_close_execution_stops_at_end {session : SessionEvidence} {quotes : QuoteEvidence}
    {price : Rat} {buy sell : EligibleClass} :
    ¬ executionAllowed session quotes session.endsAt price buy sell :=
  fun allowed => lt_irrefl _ allowed.1.2.2.2.2

def remainingMustBeCanceled (session : SessionEvidence) (now : Rat) (remaining : Nat) : Prop :=
  session.nasdaqListed ∧ session.closingCrossExecuted ∧ ¬ session.contingencyProceduresInvoked ∧
    session.endsAt ≤ now ∧ 0 < remaining

def nullifiedCrossRequiresCancellation (sameSecurity sameMatchingSession executionOccurred : Prop)
    (crossNullifiedUnder11890 : Prop) : Prop :=
  sameSecurity ∧ sameMatchingSession ∧ executionOccurred ∧ crossNullifiedUnder11890

end MarketMath.Nasdaq.Equity4.ExtendedClose
