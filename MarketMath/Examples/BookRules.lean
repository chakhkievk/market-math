import MarketMath.Examples.Witnesses

namespace MarketMath.Examples

open Nasdaq.Equity4 Nasdaq.Equity4.Rule4757

def buyTest : LOPEntry where
  side := .buy
  submission := .new
  limit := 12
  nationalBid := none
  nationalOffer := some 10

theorem lop_rejects_buy_with_only_offer : buyTest.rejects := by
  refine ⟨?_, 10, rfl, trivial, ?_⟩
  · simp [buyTest, LOPEntry.inScope, LOPSubmission.requiresCheck]
  · change (10 : Rat) + max (10 / 10) (1 / 2) < 12
    rw [max_eq_left (show (1 / 2 : Rat) ≤ 10 / 10 by decide +kernel)]
    decide +kernel

theorem lop_does_not_reject_at_buy_threshold :
    ¬ ({ buyTest with limit := 11 } : LOPEntry).rejects := by
  refine lop_threshold_equality_no_rejection _ (reference := 10) rfl ?_
  change (11 : Rat) = 10 + max (10 / 10) (1 / 2)
  rw [max_eq_left (show (1 / 2 : Rat) ≤ 10 / 10 by decide +kernel)]
  decide +kernel

theorem enabled_default_can_be_explicitly_disabled :
    effectiveAIQStrategy (some .disabled) (.direct .decrementBoth) = .disabled := rfl

theorem aiq_decrements_both_by_smaller :
    cancellationEffect (Q := Nat) .decrementBoth .resting ⟨37, 12⟩ ⟨25, 0⟩ := by
  exact ⟨rfl, rfl⟩

theorem displayed_size_rounds_down_to_lot :
    roundedDownToLot (100 : Nat) 125 100 := by
  refine ⟨⟨1, rfl⟩, by decide, ?_⟩
  intro lots bound
  change lots * 100 ≤ 125 at bound
  change lots * 100 ≤ 100
  omega

abbrev WitnessOrder (_ : Unit) := Bool
abbrev WitnessQuantity (_ : Unit) := Nat

def exampleExecution : BookAction WitnessOrder WitnessQuantity :=
  .execute (security := ()) false true 40 10 none

def submittedExample :
    OpenSystem (QuantityBook WitnessOrder WitnessQuantity) Unit
      (BookAction WitnessOrder WitnessQuantity) where
  step _ _ action _ := action = exampleExecution

def beforeExample : QuantityBook WitnessOrder WitnessQuantity :=
  fun _ order => if order then 75 else 40

def afterExample : QuantityBook WitnessOrder WitnessQuantity :=
  fun _ order => if order then 35 else 0

theorem integrated_execution_witness :
    (withEquity4BookRules submittedExample).Executes beforeExample
      [((), exampleExecution)] afterExample := by
  refine .cons ⟨rfl, ?_⟩ (.nil _)
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, trivial, ?_⟩
  intro security order unaffected
  cases security
  cases order with
  | false => exact (unaffected (Or.inl rfl)).elim
  | true => exact (unaffected (Or.inr rfl)).elim

def twoReceivers (_ : Bool) : OpenSystem Nat Nat Unit :=
  receiver

def unconstrainedReceiverWire (_ : Unit) (_ : Unit)
    (_ : OpenSystem.LocalActions (fun _ : Bool => Nat) (fun _ => Unit)) : Prop :=
  True

def activeReceiverActions : OpenSystem.LocalActions (fun _ : Bool => Nat) (fun _ => Unit)
  | false => none
  | true => some (3, ())

theorem network_has_active_and_idle_components :
    (OpenSystem.assemble twoReceivers unconstrainedReceiverWire).step
      (fun _ => 0) () () (fun node => if node then 3 else 0) := by
  refine ⟨activeReceiverActions, trivial, ⟨true, rfl⟩, ?_⟩
  intro node
  cases node <;> rfl

namespace Rule611

open US.RegNMS

def trade : Trade Unit Bool := ⟨(), true, 10, True⟩

def bid : Quotation Unit Bool := ⟨(), false, .bid, 11, True, True, True⟩

def earlierBid : PriorBest Unit Bool := ⟨{ bid with price := 10 }, 1, True⟩

def evidence : ExceptionEvidence Unit Bool where
  systemFailure := False
  materialDelay := False
  malfunction := False
  regularWay := True
  singlePriceCross := none
  quotesAtExecution := {bid}
  orderMarkedISO := False
  simultaneousISOCovers _ := False
  basedOnQuotedPrice := True
  termsReasonablyDeterminableAtCommitment := True
  priorBest := {earlierBid}
  stoppedOrder := none

theorem prior_quote_exception_at_one_second :
    trade.throughAway bid (fun _ => True) ∧
      ¬ preventionTarget611 trade bid (fun _ => True) evidence False := by
  constructor
  · refine ⟨by decide, trivial, rfl, ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
    change (10 : Rat) < 11
    decide
  · apply exception_excludes_prevention_target (exception := .priorVenueBest)
    refine ⟨earlierBid, rfl, rfl, rfl, rfl, trivial, ?_, ?_, ?_⟩
    · change (0 : Rat) < 1
      decide
    · change (1 : Rat) ≤ 1
      decide
    · change ¬ (10 : Rat) < 10
      decide

end Rule611
end MarketMath.Examples
