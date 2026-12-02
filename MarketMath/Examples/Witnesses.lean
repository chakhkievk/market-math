import MarketMath
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Order.Nat

/-! Small witnesses for the stated premises. The state carriers here serve only the proofs. -/

namespace MarketMath.Examples

open Nasdaq.Equity4.Rule4757
open Nasdaq.Equity4

theorem partial_fill_witness : ∃ fill : OrderDecrement Nat,
    decrement fill ∧ 0 < fill.remaining ∧ fill.remaining < fill.before := by
  refine ⟨⟨100, 40, 60⟩, ?_, by decide, by decide⟩
  change 60 + 40 = 100
  decide

theorem full_fill_witness : ∃ fill : OrderDecrement Nat,
    decrement fill ∧ fill.remaining = 0 ∧ 0 < fill.before := by
  refine ⟨⟨40, 40, 0⟩, ?_, rfl, by decide⟩
  change 0 + 40 = 40
  decide

theorem oversized_absent :
    ¬ Debits.InDomain (25 : Nat) 26 := by
  intro ⟨remaining, equality⟩
  exact (by decide : ¬ (26 : Nat) ≤ 25)
    (show 26 ≤ 25 by
      rw [← show remaining + 26 = 25 from equality]
      exact Nat.le_add_left 26 remaining)

def supplementalEvidence : SupplementalMatch Nat Nat where
  hasRoutingAttribute := True
  insideSpecifiedWindow := True
  insideRegularMarketHours := True
  incomingNotFullyExecutedAfterABC := True
  nbbo := ⟨10, 11⟩
  restingSide := .sell
  executionPrice := 11
  incomingSizeInTest := 100
  availableSupplementalSizeAtIncomingPrice := 100

theorem supplemental_exact_size_witness : supplementalNecessary supplementalEvidence :=
  ⟨trivial, trivial, trivial, trivial, rfl, Nat.le_refl _, by decide⟩

theorem supplemental_crossed_rejected :
    ¬ supplementalNecessary { supplementalEvidence with nbbo := ⟨12, 11⟩ } := by
  intro permitted
  exact supplemental_excludes_locked_or_crossed permitted (by decide)

theorem supplemental_disposition_witnesses :
    SupplementalDisposition (0 : Nat) 100 .complete ∧
    SupplementalDisposition (99 : Nat) 100 .cancelResidual ∧
    SupplementalDisposition (100 : Nat) 100 .retainResidual := by
  exact ⟨.complete rfl, .cancel (by decide) (by decide), .retain (by decide) (by decide)⟩

def receiver : OpenSystem Nat Nat Unit where
  step before increment _ after := after = before + increment

def sender : OpenSystem Unit Unit Nat where
  step _ _ amount _ := amount = 2 ∨ amount = 3

def link : Unit → Unit → Unit → Nat → Nat → Unit → Prop :=
  fun _ _ _ amount increment _ => increment = amount

theorem wire_has_two_possible_outputs_to_receiver :
    (sender.wire receiver link).step ((), 0) () () ((), 2) ∧
    (sender.wire receiver link).step ((), 0) () () ((), 3) := by
  exact ⟨⟨(), 2, 2, (), rfl, Or.inl rfl, rfl⟩, ⟨(), 3, 3, (), rfl, Or.inr rfl, rfl⟩⟩

theorem local_reachability_does_not_imply_wired_reachability :
    sender.Reaches () () ∧ receiver.Reaches 0 1 ∧
      ¬ (sender.wire receiver link).Reaches ((), 0) ((), 1) := by
  refine ⟨.refl, .tail .refl ⟨1, (), rfl⟩, ?_⟩
  intro reach
  have preserved : (sender.wire receiver link).Respects
      (fun before _ _ after => (before.2 = 0 ∨ 2 ≤ before.2) →
        after.2 = 0 ∨ 2 ≤ after.2) := by
    intro before _ _ after step _
    obtain ⟨_, amount, increment, _, connect, sent, received⟩ := step
    change increment = amount at connect
    change amount = 2 ∨ amount = 3 at sent
    change after.2 = before.2 + increment at received
    right
    rw [received, connect]
    have lower : 2 ≤ amount := by
      rcases sent with rfl | rfl <;> decide
    exact lower.trans (Nat.le_add_left amount before.2)
  have result := (sender.wire receiver link).invariant_of_reaches
    (fun s => s.2 = 0 ∨ 2 ≤ s.2) preserved reach (Or.inl rfl)
  exact (by decide : ¬ (1 = 0 ∨ 2 ≤ 1)) result

def privateObservation : Observation Unit Bool (fun _ => Unit) :=
  fun _ _ => Set.univ

theorem same_observation_cannot_identify_state :
    ¬ privateObservation.Certain () () {point | point = true} :=
  privateObservation.not_certain_of_counterexample () (alternative := false) (by trivial)
    (by change ¬ (false = true); decide)

def prohibited : Obligation Unit Bool where
  applies _ := True
  required _ := {event | event = false}

theorem breach_is_physically_possible :
    prohibited.Breach () true ∧ ¬ prohibited.MechanicallyEnforced (fun _ => Set.univ) := by
  have breach : prohibited.Breach () true := ⟨trivial, by change ¬ (true = false); decide⟩
  exact ⟨breach, prohibited.not_mechanicallyEnforced_of_possible_breach
    (fun _ => Set.univ) (by trivial) breach⟩

end MarketMath.Examples
