import MarketMath.Markets.US.Nasdaq.Equity4.AuctionMatching

/-! Equity 4 Rules 4752(d)(2), 4753(b)(2) and 4754(b)(2). The successive
criteria act on an explicit set of considered prices. Published thresholds
and exact residual/imbalance observations are inputs to this projection. -/

namespace MarketMath.Nasdaq.Equity4.Auction

structure PriceView where
  considered : Set Rat
  executable : Rat → Nat
  unmatchedCriterion : Rat → Nat
  enteredPriceWithResidual : Rat → Prop
  distanceReference : Option Rat

def PriceView.mostExecutable (view : PriceView) : Set Rat :=
  { price | price ∈ view.considered ∧
      ∀ other ∈ view.considered, view.executable other ≤ view.executable price }

def PriceView.leastUnmatched (view : PriceView) : Set Rat :=
  { price | price ∈ view.mostExecutable ∧
      ∀ other ∈ view.mostExecutable, view.unmatchedCriterion price ≤ view.unmatchedCriterion other }

def onlyPrice (prices : Set Rat) (price : Rat) : Prop :=
  ∀ other ∈ prices, other = price

def PriceView.residualTier (view : PriceView) : Set Rat :=
  { price | price ∈ view.leastUnmatched ∧
      (onlyPrice view.leastUnmatched price ∨ view.enteredPriceWithResidual price) }

def priceDistance (price reference : Rat) : Rat := max (price - reference) (reference - price)

/-- Opening and ordinary closing use their own inside midpoint. A halt uses
the public rule's reference for the halt type. An unavailable reference
cannot justify a distance tie-break over multiple remaining prices. -/
def PriceView.standardSelects (view : PriceView) (price : Rat) : Prop :=
  price ∈ view.residualTier ∧
    (onlyPrice view.residualTier price ∨
      ∃ reference, view.distanceReference = some reference ∧
        ∀ other ∈ view.residualTier,
          priceDistance price reference ≤ priceDistance other reference)

theorem selected_price_maximizes_executable_shares {view : PriceView} {selected other : Rat}
    (choice : view.standardSelects selected) (candidate : other ∈ view.considered) :
    view.executable other ≤ view.executable selected :=
  choice.1.1.1.2 other candidate

theorem unmatched_criterion_cannot_choose_lower_volume {view : PriceView} {selected other : Rat}
    (choice : view.standardSelects selected) (candidate : other ∈ view.mostExecutable) :
    view.unmatchedCriterion selected ≤ view.unmatchedCriterion other :=
  choice.1.1.2 other candidate

theorem unresolved_distance_tie_requires_a_reference {view : PriceView} {selected other : Rat}
    (choice : view.standardSelects selected) (candidate : other ∈ view.residualTier)
    (distinct : other ≠ selected) : ∃ reference, view.distanceReference = some reference := by
  rcases choice.2 with unique | ⟨reference, found, _⟩
  · exact (distinct (unique other candidate)).elim
  · exact ⟨reference, found⟩

def PriceView.within (view : PriceView) (allowed : Set Rat) : PriceView :=
  { view with considered := view.considered ∩ allowed }

def PriceView.benchmarked (view : PriceView) (outsidePublishedThreshold : Rat → Prop)
    (allowed : Set Rat) (base adjusted : Rat) : Prop :=
  view.standardSelects base ∧
    ((¬ outsidePublishedThreshold base ∧ adjusted = base) ∨
      (outsidePublishedThreshold base ∧ (view.within allowed).standardSelects adjusted))

theorem benchmark_reselection_uses_in_range_price {view : PriceView} {outside : Rat → Prop}
    {allowed : Set Rat} {base adjusted : Rat} (choice : view.benchmarked outside allowed base adjusted)
    (beyond : outside base) : adjusted ∈ allowed := by
  rcases choice.2 with unchanged | changed
  · exact (unchanged.1 beyond).elim
  · exact changed.2.1.1.1.1.2

structure OpeningPriceTests where
  testAReference : Option Rat
  testAMargin : Rat
  lastSaleAfter0915BeforeCross : Option Rat
  testBMargin : Rat
  crossBestBid : Option Rat
  crossBestOffer : Option Rat
  testCMargin : Rat

def withinReferenceRange (reference : Option Rat) (margin price : Rat) : Prop :=
  ∃ anchor, reference = some anchor ∧ anchor - margin ≤ price ∧ price ≤ anchor + margin

def OpeningPriceTests.passesA (data : OpeningPriceTests) (price : Rat) : Prop :=
  withinReferenceRange data.testAReference data.testAMargin price

def OpeningPriceTests.passesB (data : OpeningPriceTests) (price : Rat) : Prop :=
  withinReferenceRange data.lastSaleAfter0915BeforeCross data.testBMargin price

def OpeningPriceTests.cReference (data : OpeningPriceTests) (price : Rat) : Option Rat :=
  let baseline := data.testAReference.getD 0
  if baseline < price then data.crossBestBid else
    if price < baseline then data.crossBestOffer else none

def OpeningPriceTests.passesC (data : OpeningPriceTests) (price : Rat) : Prop :=
  withinReferenceRange (data.cReference price) data.testCMargin price

inductive OpeningTest | a | b | c
  deriving DecidableEq

/-- A, B and C in prescribed order. An absent observation must be established
by the evidence provider. `none` denotes the case in which no test passes. -/
def OpeningPriceTests.outcome (data : OpeningPriceTests) (price : Rat) :
    Option OpeningTest → Prop
  | some .a => data.passesA price
  | some .b => ¬ data.passesA price ∧ data.passesB price
  | some .c => ¬ data.passesA price ∧ ¬ data.passesB price ∧ data.passesC price
  | none => ¬ data.passesA price ∧ ¬ data.passesB price ∧ ¬ data.passesC price

theorem test_c_uses_bid_if_reference_absent_and_price_positive {data : OpeningPriceTests}
    {price : Rat} (missing : data.testAReference = none) (positive : 0 < price) :
    data.cReference price = data.crossBestBid := by
  simp [OpeningPriceTests.cReference, missing, positive]

theorem test_b_cannot_follow_a_pass {data : OpeningPriceTests} {price : Rat}
    (passed : data.outcome price (some .a)) : ¬ data.outcome price (some .b) :=
  fun later => later.1 passed

inductive HaltReference
  | ipo (offeringPrice : Rat)
  | privatePlacement (lastPrice consultationFallback : Option Rat)
  | capitalRaiseDirectListing (lowestDisclosedPrice : Rat)
  | alreadyTraded (lastNasdaqPrice : Rat)
  | notYetTraded (previousNasdaqOfficialClose : Rat)
  | previouslyOTC (mostRecentOTCPrice : Rat)

def HaltReference.price : HaltReference → Option Rat
  | .ipo offered => some offered
  | .privatePlacement last fallback => last.orElse (fun _ => fallback)
  | .capitalRaiseDirectListing lowest => some (lowest * (4 / 5))
  | .alreadyTraded latest => some latest
  | .notYetTraded previous => some previous
  | .previouslyOTC latest => some latest

variable {Order : Type*} [DecidableEq Order]

/-- Executable volume at every considered price comes from exactly this
security's feasible allocations. The secondary metric has a separate adapter
because the cross rules count different named classes of unpaired shares. -/
def PriceView.agreesWithExecutable (view : PriceView) (matching : MatchingView Order)
    (cross : Cross) : Prop :=
  ∀ price ∈ view.considered, matching.hasVolume cross price (view.executable price)

theorem standard_selection_dominates_every_feasible_candidate {view : PriceView}
    {matching : MatchingView Order} {cross : Cross} {selected other : Rat} {fills : List (Fill Order)}
    (scores : view.agreesWithExecutable matching cross) (choice : view.standardSelects selected)
    (candidate : other ∈ view.considered) (feasible : matching.feasible cross other fills) :
    pairedShares fills ≤ view.executable selected := by
  obtain ⟨best, optimal, volume⟩ := scores other candidate
  exact (le_trans (optimal.2 _ feasible)
    (volume ▸ selected_price_maximizes_executable_shares choice candidate))

/-- A certified Rule 4703(l) displacement and an allocation at the
provisional price establish the partial-fill trigger for the original rank. -/
structure DisplacedInterest (Order : Type*) where
  order : Order
  originalRankedPrice : Rat
  documentedPostOnlyAdjustment : Prop

def postOnlyOverride (available : Order → Nat) (provisionalFills : List (Fill Order))
    (affected : Set (DisplacedInterest Order)) (provisional selected : Rat) : Prop :=
  let triggers := fun order : DisplacedInterest Order =>
    order ∈ affected ∧ order.documentedPostOnlyAdjustment ∧
      0 < sharesAllocatedTo order.order provisionalFills ∧
      sharesAllocatedTo order.order provisionalFills < available order.order
  ((¬ ∃ order, triggers order) ∧ selected = provisional) ∨
    ∃ order, triggers order ∧ selected = order.originalRankedPrice

end MarketMath.Nasdaq.Equity4.Auction
