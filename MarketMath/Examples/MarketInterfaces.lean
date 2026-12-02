import MarketMath.Examples.BookRules

namespace MarketMath.Examples

open Nasdaq.Equity4 Nasdaq.Equity4.Rule4757
open Nasdaq.Equity4.Rule4759 Nasdaq.Equity4.Rule4763

def offerOnly : SelectedSnapshot where
  phase := .nonNight
  eligibleCenter := {.nasdaq}
  relativeLag _ := .primaryApplicable
  source := primaryQuoteFeed
  read _ _ side :=
    match side with
    | .buy => .unobserved
    | .sell => .eligiblePrice 10

theorem observed_offer_binds_limit_order_setup : offerOnly.bindsLOPReference buyTest := by
  change offerOnly.nationalSide .sell (some 10)
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro _ _ impossible
    cases impossible
  · refine ⟨⟨.nasdaq, rfl, rfl⟩, ?_⟩
    intro price observed
    obtain ⟨_, _, h⟩ := observed
    have same : (10 : Rat) = price := SideReading.eligiblePrice.inj h
    subst price
    exact lt_irrefl _

theorem unobserved_bid_is_not_an_absent_bid : ¬ offerOnly.nationalSide .buy none :=
  incomplete_quote_side_has_no_reference (center := .nasdaq) rfl rfl

theorem triggered_at_exact_ten_percent_decline :
    listingMarketTrigger True True .tradingStartedWithoutCross (.closingPrice 100) 90 := by
  refine ⟨trivial, trivial, trivial, 100, rfl, ?_⟩
  decide +kernel

def issuerView : IssuerActionView WitnessOrder where
  qualifyingIssuerAction _ := True
  nasdaqMarketCenterEligible _ := True
  immediatelyBeforeFourAMOpeningOnExDate _ := True
  openResidentInterest _ order := order = false

def issuerBookEvidence : BookEvidence WitnessOrder where
  quotations _ := offerOnly
  shortSaleRestriction _ := ⟨False, False, none, 0⟩
  saleMark _ _ := .longSale
  initialDisplay _ _ := none
  issuerActionView := issuerView

def issuerAction : BookAction WitnessOrder WitnessQuantity :=
  .cancelForIssuerAction issuerView.cancellationScope

def issuerCandidate :
    OpenSystem (QuantityBook WitnessOrder WitnessQuantity) Unit
      (BookAction WitnessOrder WitnessQuantity) where
  step _ _ action _ := action = issuerAction

def afterIssuer : QuantityBook WitnessOrder WitnessQuantity :=
  fun _ order => if order then 75 else 0

theorem issuer_action_update_on_shared_book :
    (withObservedBookRules issuerCandidate (fun _ _ => issuerBookEvidence)).step
      beforeExample () issuerAction afterIssuer := by
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  change (∀ (security : Unit) (order : Bool),
    (⟨security, order⟩ : Sigma WitnessOrder) ∈ issuerView.cancellationScope →
      afterIssuer security order = 0) ∧
    unchangedOutside beforeExample afterIssuer issuerView.cancellationScope
  constructor
  · intro security order inScope
    have isFalse : order = false := inScope.2.2.2
    subst order
    rfl
  · intro security order unaffected
    cases order with
    | false => exact (unaffected ⟨trivial, trivial, trivial, rfl⟩).elim
    | true => rfl

namespace SettlementExamples

open MarketMath.US.Settlement

def business (day : Nat) : Prop := day = 5 ∨ day = 8 ∨ day = 9

theorem friday_to_monday_is_one_business_day :
    BusinessDaysAfter business 1 5 8 := by
  refine ⟨8, ⟨by decide, Or.inr (Or.inl rfl), ?_⟩, rfl⟩
  intro day afterFriday openDay
  rcases openDay with rfl | rfl | rfl <;> omega

theorem friday_to_tuesday_is_two_business_days :
    BusinessDaysAfter business 2 5 9 := by
  obtain ⟨_, monday, rfl⟩ := friday_to_monday_is_one_business_day
  refine ⟨8, monday, 9, ⟨by decide, Or.inr (Or.inr rfl), ?_⟩, rfl⟩
  intro day afterMonday openDay
  rcases openDay with rfl | rfl | rfl <;> omega

def ordinarySecurity : SecurityEvidence :=
  ⟨False, False, False, False, False, False, False, True, True, False, False⟩

def ordinaryContract : Contract Nat where
  brokerDealerEffectsSecurityPurchaseOrSaleContract := True
  security := ordinarySecurity
  offering := ⟨False, False, False, 0, False, False, none⟩
  contractDay := 5
  terms := ⟨8, 8⟩
  expresslyAgreedAtTransaction := none

theorem ordinary_friday_contract_can_specify_monday :
    ordinaryContract.subjectToA ∧ ordinaryContract.complies15c6_1 business := by
  constructor
  · simp [Contract.subjectToA, ordinaryContract, ordinarySecurity,
      SecurityEvidence.excludedFromParagraphA, OfferingEvidence.paragraphC]
  · constructor
    · intro _
      exact Or.inr ⟨8, friday_to_monday_is_one_business_day, by decide, by decide⟩
    · intro outOfScope
      exact outOfScope.2.1.elim

end SettlementExamples

namespace CNSExamples

open US.NSCC

def trade : ClearingTrade WitnessQuantity Bool Nat :=
  ⟨⟨(), 40, 10⟩, false, true, 5⟩

def lockedInAdmission : AdmissionEvidence :=
  ⟨True, .lockedIn, True, False, False, False⟩

theorem validated_locked_in_trade_has_two_nscc_legs :
    novates lockedInAdmission trade ⟨.nscc, .member true, trade.details⟩
      ⟨.member false, .nscc, trade.details⟩ := by
  refine ⟨⟨trivial, trivial, ?_, fun impossible => impossible⟩, rfl, rfl⟩
  intro comparison
  change SubmissionKind.lockedIn = .bilateralMember at comparison
  cases comparison

def openingPosition : Positions Unit (fun _ : Unit => Int) := fun _ _ => -25
def nettedPosition : Positions Unit (fun _ : Unit => Int) := fun _ _ => 15

theorem eligible_new_volume_nets_against_open_fails :
    netsPosition openingPosition (fun _ _ => 75) (fun _ _ => 35) nettedPosition := by
  intro _ _
  change (15 : Int) = -25 + (75 - 35)
  decide

end CNSExamples
end MarketMath.Examples
