import MarketMath.Examples.TradingUnits

namespace MarketMath.Examples.Auctions

open Nasdaq.Equity4 Nasdaq.Equity4.Auction Nasdaq.Equity4.Rule4757

def bidAndOfferInterest (order : Bool) : Interest where
  side := if order then .sell else .buy
  classification := .other
  eligibleForCross := True
  effectiveLimit := some 10

def symmetricMatchView : MatchingView Bool where
  interest := bidAndOfferInterest
  available _ := 5
  additionalAllocationRules _ _ := True

def fiveShareFill : Fill Bool := ⟨false, true, 5⟩

theorem two_eligible_orders_attain_five_share_maximum_for_cross (cross : Cross) :
    symmetricMatchView.maximizesAt cross 10 [fiveShareFill] := by
  have countForBuy (fills : List (Fill Bool))
      (valid : ∀ fill ∈ fills, fill.valid cross 10 bidAndOfferInterest) :
      sharesAllocatedTo false fills = pairedShares fills := by
    induction fills with
    | nil => rfl
    | cons fill rest ih =>
      have heads := valid fill (List.mem_cons_self)
      have buy : fill.buyOrder = false := by
        cases id : fill.buyOrder with
        | false => rfl
        | true =>
          have impossible := heads.2.1
          rw [id] at impossible
          cases impossible
      have sell : fill.sellOrder = true := by
        cases id : fill.sellOrder with
        | true => rfl
        | false =>
          have impossible := heads.2.2.1
          rw [id] at impossible
          cases impossible
      have tail := ih (fun other belongs => valid other (List.mem_cons_of_mem _ belongs))
      simp [sharesAllocatedTo, pairedShares, Fill.sharesFor, buy, sell, tail]
  refine ⟨⟨?_, ?_, trivial⟩, ?_⟩
  · intro fill member
    rcases List.mem_singleton.mp member with rfl
    refine ⟨by decide, rfl, rfl, trivial, trivial, le_rfl, le_rfl, ?_⟩
    cases cross <;> first | exact trivial | (constructor <;> intro impossible <;> cases impossible)
  · intro order
    cases order <;> decide
  · intro alternative feasible
    have same := countForBuy alternative feasible.1
    rw [← same]
    exact feasible.2.1 false

theorem two_eligible_orders_attain_five_share_maximum :
    symmetricMatchView.maximizesAt .closing 10 [fiveShareFill] :=
  two_eligible_orders_attain_five_share_maximum_for_cross .closing

def uniquePrice : PriceView where
  considered := {10}
  executable _ := 5
  unmatchedCriterion _ := 0
  enteredPriceWithResidual _ := False
  distanceReference := some 10

def regularClose : Run Bool where
  context := .closing (some (10, 10)) ⟨fun _ => False, Set.univ⟩
  view := symmetricMatchView
  prices := uniquePrice
  interestCountedForPriceTie := []
  basePrice := 10
  provisionalPrice := 10
  provisionalFills := [fiveShareFill]
  displacedInterest := ∅
  selectedPrice := 10
  fills := [fiveShareFill]

theorem ordinary_closing_cross_has_a_fully_evidenced_run : regularClose.valid := by
  have onlyCandidate {price : Rat} (h : price ∈ uniquePrice.considered) : price = 10 := h
  have choice : uniquePrice.standardSelects 10 :=
    ⟨⟨⟨⟨rfl, fun _ _ => le_rfl⟩, fun _ _ => le_rfl⟩,
      Or.inl (fun _ inTier => onlyCandidate inTier.1.1)⟩,
      Or.inl (fun _ inTier => onlyCandidate inTier.1.1.1)⟩
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, choice, Or.inl ⟨id, rfl⟩⟩, trivial,
    two_eligible_orders_attain_five_share_maximum, Or.inl ⟨?_, rfl⟩,
    two_eligible_orders_attain_five_share_maximum, by decide⟩
  · intro price considered
    obtain rfl := onlyCandidate considered
    exact ⟨[fiveShareFill], two_eligible_orders_attain_five_share_maximum, rfl⟩
  · refine ⟨List.nodup_nil, ?_⟩
    intro order
    constructor
    · intro empty
      cases empty
    · intro counted
      have impossible : False := counted.2.2
      exact impossible.elim
  · intro price considered
    obtain rfl := onlyCandidate considered
    exact ⟨[fiveShareFill], two_eligible_orders_attain_five_share_maximum, rfl, fun _ _ => Nat.zero_le _⟩
  · decide +kernel
  · rintro ⟨order, inEmpty, _⟩
    exact inEmpty

def closeBookBefore : QuantityBook (fun _ : Unit => Bool) (fun _ => Nat) := fun _ _ => 5
def closeBookAfter : QuantityBook (fun _ : Unit => Bool) (fun _ => Nat) := fun _ _ => 0

theorem closing_run_transfers_both_book_balances :
    regularClose.bookStep () closeBookBefore closeBookAfter := by
  refine ⟨ordinary_closing_cross_has_a_fully_evidenced_run, rfl, ?_, ?_⟩
  · intro order
    cases order <;> decide
  · intro security _ outside
    cases security
    exact (outside rfl).elim

def twamExampleQuotes (second : Nat) : TWAMReading :=
  if second < 57540 then .quote (1999 / 100) (2001 / 100) else .quote (1995 / 100) (1997 / 100)

set_option maxHeartbeats 800000 in
theorem published_twam_example_has_exact_mean :
    rawTWAM twamExampleQuotes = some (14486 / 725) := by
  decide +kernel

end MarketMath.Examples.Auctions
