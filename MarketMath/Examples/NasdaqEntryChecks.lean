import MarketMath.Markets.US.Nasdaq.Equity4.CoreEntryChecks
import MarketMath.Examples.NasdaqRefinement

/-! # Witnesses for anti-internalization and Limit Order Protection

1. The crossing bid and offer of `NasdaqRefinement.book` trade in the universal market.
   When both belong to one AIQ group and the incoming strategy is active, they cannot
   trade on the venue: a third way crossed books persist.
2. `decrementBoth` is realised on that book, so `aiq_effect_realised` has a model.
3. A buy at 20 against a national offer of 10 is rejected by LOP (threshold 11), so it
   can never be submitted on the venue.
-/

namespace MarketMath.Examples.NasdaqEntryChecks

open MarketMath.Core MarketMath.Nasdaq.Equity4 MarketMath.Nasdaq.Equity4.CoreEntryChecks
open MarketMath.Examples.NasdaqRefinement MarketMath.Nasdaq.Equity4.Rule4757

def anyBase : Venue Ids ℕ ℕ ℚ := ⟨fun _ _ _ => True⟩

def sameFirm : Environment (fun _ : Unit => ℕ) ℕ ℕ Unit :=
  { aiqGroup := fun _ _ => some ()
    aiqStrategy := fun _ _ => .direct .cancelOldest
    resting := fun _ id => id = ⟨(), 1⟩
    lopEntry := fun _ _ => none }

theorem same_firm_cannot_trade (price quantity : ℚ) (next : S) :
    ¬ (venue anyBase sameFirm).system.step book (.trade ⟨(), 0⟩ ⟨(), 1⟩ price quantity) () next :=
  (no_self_trade (base := anyBase) (env := sameFirm) (before := book) (after := next)
    (incoming := ⟨(), 0⟩) (resting := ⟨(), 1⟩) (price := price) (quantity := quantity) rfl
    ⟨(), rfl, rfl, by simp [AIQStrategy.incomingAction, sameFirm]⟩).1

theorem same_firm_would_trade_universally :
    ∃ next, book.Step (.trade ⟨(), 0⟩ ⟨(), 1⟩ (19 / 2) 3) next := by
  obtain ⟨next, step⟩ := nasdaq_trade_is_possible
  exact ⟨next, step.1⟩

theorem decrement_both_realised :
    ∃ labels after, (venue anyBase sameFirm).system.Executes book labels after ∧
      cancellationEffect .decrementBoth .resting
        ⟨CoreRefinement.project book () 0, CoreRefinement.project book () 1⟩
        ⟨CoreRefinement.project after () 0, CoreRefinement.project after () 1⟩ :=
  aiq_effect_realised (security := ()) (incoming := (0 : ℕ)) (resting := (1 : ℕ)) sameFirm
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) book
    (by intro id mem; simp only [book] at mem ⊢; split_ifs <;> norm_num)
    (by decide) (by simp [book]) (by simp [book]) .decrementBoth .resting

def farBuy : LOPEntry where
  side := .buy
  submission := .new
  limit := 20
  nationalBid := some 9
  nationalOffer := some 10

def lopEnv : Environment (fun _ : Unit => ℕ) ℕ ℕ Unit :=
  { sameFirm with lopEntry := fun _ _ => some farBuy }

theorem far_buy_is_rejected : farBuy.rejects := by
  refine ⟨by simp [LOPEntry.inScope, LOPSubmission.requiresCheck, farBuy], 10, rfl, trivial, ?_⟩
  norm_num [lopOutside, lopThreshold, lopLimit, farBuy]

theorem far_buy_never_enters (terms : Core.Order ℕ ℕ ℚ) (next : S) :
    ¬ (venue anyBase lopEnv).system.step book (.submit ⟨(), 2⟩ terms) () next :=
  lop_rejected_never_enters rfl far_buy_is_rejected

end MarketMath.Examples.NasdaqEntryChecks
