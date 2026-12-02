import MarketMath.Markets.US.Nasdaq.Equity4.SpecialClosingCross
import MarketMath.Markets.US.Nasdaq.Equity4.ClosingContingency
import MarketMath.Markets.US.Nasdaq.Equity4.OrderUnits

/-! One auction event in the same security-indexed quantity state as ordinary
book events. A particular venue instance supplies the observed cross phase,
rank/eligibility adapters, and publication/clearing availability. -/

namespace MarketMath.Nasdaq.Equity4.Auction

structure Benchmark where
  outsidePublishedThreshold : Rat → Prop
  permittedPrice : Set Rat

inductive CrossContext
  | opening (insideBidOfferAt0930 : Option (Rat × Rat)) (benchmark : Benchmark)
      (tests : OpeningPriceTests)
  | closing (insideBidOfferAtCross : Option (Rat × Rat)) (benchmark : Benchmark)
  | halt (reference : HaltReference)

def CrossContext.kind : CrossContext → Cross
  | .opening .. => .opening
  | .closing .. => .closing
  | .halt _ => .halt

def insideMidpoint (inside : Option (Rat × Rat)) : Option Rat :=
  inside.map fun (bid, offer) => (bid + offer) / 2

def CrossContext.reference : CrossContext → Option Rat
  | .opening inside .. | .closing inside .. => insideMidpoint inside
  | .halt data => data.price

def CrossContext.provisionalSelection (context : CrossContext) (prices : PriceView)
    (base provisional : Rat) : Prop :=
  prices.distanceReference = context.reference ∧
    match context with
    | .opening _ band _ | .closing _ band =>
        prices.benchmarked band.outsidePublishedThreshold band.permittedPrice base provisional
    | .halt _ => prices.standardSelects base ∧ provisional = base

def CrossContext.permitsExecution (context : CrossContext) (provisional : Rat) : Prop :=
  match context with
  | .opening _ _ tests => ∃ test, tests.outcome provisional (some test)
  | .closing .. | .halt _ => True

theorem failed_opening_price_tests_preclude_execution {inside : Option (Rat × Rat)}
    {band : Benchmark} {tests : OpeningPriceTests} {provisional : Rat}
    (failed : tests.outcome provisional none) :
    ¬ (CrossContext.opening inside band tests).permitsExecution provisional := by
  rintro ⟨test, passes⟩
  cases test with
  | a => exact failed.1 passes
  | b => exact failed.2.1 passes.2
  | c => exact failed.2.2 passes.2.2

structure Run (Order : Type*) where
  context : CrossContext
  view : MatchingView Order
  prices : PriceView
  interestCountedForPriceTie : List Order
  basePrice : Rat
  provisionalPrice : Rat
  provisionalFills : List (Fill Order)
  displacedInterest : Set (DisplacedInterest Order)
  selectedPrice : Rat
  fills : List (Fill Order)

def Run.valid {Order : Type*} [DecidableEq Order] (run : Run Order) : Prop :=
  run.prices.agreesWithExecutable run.view run.context.kind ∧
    run.prices.agreesWithUnmatched run.view run.context.kind run.interestCountedForPriceTie ∧
    run.context.provisionalSelection run.prices run.basePrice run.provisionalPrice ∧
    run.context.permitsExecution run.provisionalPrice ∧
    run.view.maximizesAt run.context.kind run.provisionalPrice run.provisionalFills ∧
    postOnlyOverride run.view.available run.provisionalFills run.displacedInterest
      run.provisionalPrice run.selectedPrice ∧
    run.view.maximizesAt run.context.kind run.selectedPrice run.fills ∧
    0 < pairedShares run.fills

theorem every_cross_fill_respects_selected_price_and_pair_classes {Order : Type*} [DecidableEq Order]
    {run : Run Order} {fill : Fill Order} (valid : run.valid) (included : fill ∈ run.fills) :
    fill.valid run.context.kind run.selectedPrice run.view.interest := by
  obtain ⟨_, _, _, _, _, _, final, _⟩ := valid
  exact final.1.1 fill included

universe s v i p d

variable {Security : Type s} {OrderId : Security → Type v}
variable [∀ security, DecidableEq (OrderId security)]

def Run.bookStep (security : Security) (run : Run (OrderId security))
    (before after : QuantityBook OrderId (fun _ => Nat)) : Prop :=
  run.valid ∧ run.view.available = before security ∧
    allocationDebitsBook security before after run.fills

def SpecialCloseRun.bookStep (security : Security) (run : SpecialCloseRun (OrderId security))
    (before after : QuantityBook OrderId (fun _ => Nat)) : Prop :=
  run.valid ∧ run.forActualExecution.available = before security ∧
    allocationDebitsBook security before after run.fills

structure FailedOpening (Order : Type*) where
  insideBidOfferAt0930 : Option (Rat × Rat)
  benchmark : Benchmark
  tests : OpeningPriceTests
  view : MatchingView Order
  prices : PriceView
  interestCountedForPriceTie : List Order
  basePrice : Rat
  provisionalPrice : Rat

def FailedOpening.cancellationApplies {O : Type*} (failure : FailedOpening O) (order : O) : Prop :=
  let interest := failure.view.interest order
  interest.eligibleForCross ∧
    (interest.classification.openingProtected ∨ interest.classification = .openingImbalanceOnly)

/-- Opening Price Test failure cancels the named auction interest. Normal
session activation and any post-cancellation reporting have their own events. -/
def FailedOpening.bookStep (security : Security) (failure : FailedOpening (OrderId security))
    (before after : QuantityBook OrderId (fun _ => Nat)) : Prop :=
  let context := CrossContext.opening failure.insideBidOfferAt0930 failure.benchmark failure.tests
  failure.prices.agreesWithExecutable failure.view .opening ∧
    failure.prices.agreesWithUnmatched failure.view .opening failure.interestCountedForPriceTie ∧
    context.provisionalSelection failure.prices failure.basePrice failure.provisionalPrice ∧
    failure.tests.outcome failure.provisionalPrice none ∧ failure.view.available = before security ∧
    (∀ order, failure.cancellationApplies order → after security order = 0) ∧
    (∀ order, ¬ failure.cancellationApplies order → after security order = before security order) ∧
    unchangedOutside before after {key : Sigma OrderId | key.1 = security}

inductive Action (OrderId : Security → Type v)
  | book (action : UnitSensitiveAction OrderId)
  | cross {security : Security} (run : Run (OrderId security))
  | failedOpening {security : Security} (failure : FailedOpening (OrderId security))
  | specialClose {security : Security} (run : SpecialCloseRun (OrderId security))
  | contingencyCancel {security : Security} (action : ClosingContingency.Cancellation (OrderId security))

/-- Continue to apply the already constrained ordinary book relation on the
common state. The outer candidate supplies phase admission and other venue
facts for the cross, all of which are retained by the restriction. -/
def withCrossRules {Input : Type i}
    (candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Action OrderId))
    (book : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId)) :
    OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Action OrderId) :=
  candidate.restrict fun before input action after =>
    match action with
    | .book output => book.step before input output after
    | .cross (security := security) run => run.bookStep security before after
    | .failedOpening (security := security) failure => failure.bookStep security before after
    | .specialClose (security := security) run => run.bookStep security before after
    | .contingencyCancel (security := security) action => action.bookStep security before after

theorem cross_step_debits_book_and_clears_same_price {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Action OrderId)}
    {book : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId)}
    {before after : QuantityBook OrderId (fun _ => Nat)} {input : Input} {security : Security}
    {run : Run (OrderId security)} {fill : Fill (OrderId security)}
    (step : (withCrossRules candidate book).step before input (.cross run) after)
    (included : fill ∈ run.fills) :
    fill.valid run.context.kind run.selectedPrice run.view.interest ∧
      after security fill.buyOrder + fill.shares ≤ before security fill.buyOrder ∧
      after security fill.sellOrder + fill.shares ≤ before security fill.sellOrder :=
  ⟨every_cross_fill_respects_selected_price_and_pair_classes step.2.1 included,
    included_fill_debits_both_book_legs step.2.2.2 included⟩

theorem failed_opening_step_cancels_scoped_interest {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Action OrderId)}
    {book : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId)}
    {before after : QuantityBook OrderId (fun _ => Nat)} {input : Input} {security : Security}
    {failure : FailedOpening (OrderId security)} {order : OrderId security}
    (step : (withCrossRules candidate book).step before input (.failedOpening failure) after)
    (inScope : failure.cancellationApplies order) : after security order = 0 := by
  obtain ⟨_, _, _, _, _, cancels, _, _⟩ := step.2
  exact cancels order inScope

theorem special_close_step_uses_band_and_debits_both_legs {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Action OrderId)}
    {book : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId)}
    {before after : QuantityBook OrderId (fun _ => Nat)} {input : Input} {security : Security}
    {run : SpecialCloseRun (OrderId security)} {fill : Fill (OrderId security)}
    (step : (withCrossRules candidate book).step before input (.specialClose run) after)
    (included : fill ∈ run.fills) :
    run.band.contains run.selectedPrice ∧
      after security fill.buyOrder + fill.shares ≤ before security fill.buyOrder ∧
      after security fill.sellOrder + fill.shares ≤ before security fill.sellOrder := by
  obtain ⟨_, _, _, _, _, _, price, _, _⟩ := step.2.1
  exact ⟨special_close_selected_price_stays_within_band price,
    included_fill_debits_both_book_legs step.2.2.2 included⟩

theorem contingency_step_removes_designated_close_interest {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Action OrderId)}
    {book : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId)}
    {before after : QuantityBook OrderId (fun _ => Nat)} {input : Input} {security : Security}
    {action : ClosingContingency.Cancellation (OrderId security)} {order : OrderId security}
    (step : (withCrossRules candidate book).step before input (.contingencyCancel action) after)
    (inScope : action.designatedCloseInterestResidingInNasdaq order) : after security order = 0 :=
  step.2.2.1 order inScope

theorem contingency_step_preserves_other_interest_in_security {Input : Type i}
    {candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (Action OrderId)}
    {book : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId)}
    {before after : QuantityBook OrderId (fun _ => Nat)} {input : Input} {security : Security}
    {action : ClosingContingency.Cancellation (OrderId security)} {order : OrderId security}
    (step : (withCrossRules candidate book).step before input (.contingencyCancel action) after)
    (outside : ¬ action.designatedCloseInterestResidingInNasdaq order) :
    after security order = before security order :=
  step.2.2.2.1 order outside

def Run.clears {O : Type*} {Participant : Type p} {Day : Type d} (run : Run O) (security : Security)
    (fill : Fill O) (owners : O → Participant) (day : Day)
    (record : ClearingTrade (fun _ : Security => Nat) Participant Day) : Prop :=
  fill ∈ run.fills ∧ ClearingHandoff security run.selectedPrice fill owners day record

theorem auction_clearing_matches_selected_price_and_quantity {O : Type*}
    {Participant : Type p} {Day : Type d} {run : Run O} {security : Security}
    {fill : Fill O} {owners : O → Participant} {day : Day}
    {record : ClearingTrade (fun _ : Security => Nat) Participant Day}
    (cleared : run.clears security fill owners day record) :
    record.participantReport.1.price = run.selectedPrice ∧
      record.participantReport.1.quantity = fill.shares := by
  have details := cleared.2.1
  change record.details.price = run.selectedPrice ∧ record.details.quantity = fill.shares
  exact ⟨congrArg TradeDetails.price details,
    congrArg (fun detail : TradeDetails (fun _ : Security => Nat) => detail.quantity) details⟩

end MarketMath.Nasdaq.Equity4.Auction
