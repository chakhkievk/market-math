import MarketMath.Markets.US.Nasdaq.Equity4.BookProcessing
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-! Thresholds in exact USD per share under Equity 4 Rule 4757(c). -/

namespace MarketMath.Nasdaq.Equity4.Rule4757

inductive LOPSubmission where
  | new
  | modification (newTimestamp newPriority : Bool)

def LOPSubmission.requiresCheck : LOPSubmission → Prop
  | .new => True
  | .modification timestamp priority => timestamp = true ∧ priority = true

/-- Local inputs to the check. The quotation is national, and the two
sides can be independently absent. Exception flags refer to this submission. -/
structure LOPEntry where
  side : Side
  submission : LOPSubmission
  limit : Rat
  nationalBid : Option Rat
  nationalOffer : Option Rat
  marketPegged : Bool := false
  primaryPegged : Bool := false
  marketMakerPeg : Bool := false
  intermarketSweep : Bool := false
  midpointPegWithDiscretionPrice : Bool := false
  designatedOpeningCross : Bool := false
  designatedReopeningCross : Bool := false
  designatedClosingCross : Bool := false
  designatedIPO : Bool := false
  tradingDay : Bool := true
  haltedOrPaused : Bool := false

def LOPEntry.reference (entry : LOPEntry) : Option Rat :=
  match entry.side with
  | .buy => entry.nationalOffer
  | .sell => entry.nationalBid

def LOPEntry.inScope (entry : LOPEntry) : Prop :=
  entry.submission.requiresCheck ∧ entry.tradingDay = true ∧
    entry.haltedOrPaused = false ∧ entry.marketPegged = false ∧
    entry.primaryPegged = false ∧ entry.marketMakerPeg = false ∧
    entry.intermarketSweep = false ∧ entry.midpointPegWithDiscretionPrice = false ∧
    entry.designatedOpeningCross = false ∧ entry.designatedReopeningCross = false ∧
    entry.designatedClosingCross = false ∧ entry.designatedIPO = false

def lopLimit (reference : Rat) : Rat := max (reference / 10) (1 / 2)

def lopThreshold (side : Side) (reference : Rat) : Rat :=
  match side with
  | .buy => reference + lopLimit reference
  | .sell => reference - lopLimit reference

def lopOutside (side : Side) (limit reference : Rat) : Prop :=
  match side with
  | .buy => lopThreshold .buy reference < limit
  | .sell => limit < lopThreshold .sell reference

def lopReferenceEligible (side : Side) (reference : Rat) : Prop :=
  match side with
  | .buy => True
  | .sell => (1 / 2 : Rat) < reference

/-- A rejection mandated by LOP for this incoming limit-priced submission. -/
def LOPEntry.rejects (entry : LOPEntry) : Prop :=
  entry.inScope ∧ ∃ reference, entry.reference = some reference ∧
    lopReferenceEligible entry.side reference ∧ lopOutside entry.side entry.limit reference

theorem lop_no_reference_no_rejection (entry : LOPEntry)
    (missing : entry.reference = none) : ¬ entry.rejects := by
  intro rejected
  obtain ⟨_, reference, found, _, _⟩ := rejected
  rw [missing] at found
  cases found

theorem lop_threshold_equality_no_rejection (entry : LOPEntry) {reference : Rat}
    (found : entry.reference = some reference)
    (atThreshold : entry.limit = lopThreshold entry.side reference) : ¬ entry.rejects := by
  intro rejected
  obtain ⟨_, other, h, _, outside⟩ := rejected
  have same := Option.some.inj (found.symm.trans h)
  subst other
  rw [atThreshold] at outside
  have impossible (side : Side) : ¬ lopOutside side (lopThreshold side reference) reference := by
    cases side <;> simp [lopOutside]
  exact impossible entry.side outside

theorem lop_sell_at_or_below_bid_floor (entry : LOPEntry) {bid : Rat}
    (sell : entry.side = .sell) (ref : entry.nationalBid = some bid)
    (atOrBelow : bid ≤ (1 / 2 : Rat)) : ¬ entry.rejects := by
  intro rejected
  obtain ⟨_, reference, found, eligible, _⟩ := rejected
  have expected : entry.reference = some bid := by
    simpa [LOPEntry.reference, sell] using ref
  have same := Option.some.inj (expected.symm.trans found)
  subst reference
  rw [sell] at eligible
  change (1 / 2 : Rat) < bid at eligible
  exact not_lt_of_ge atOrBelow eligible

end MarketMath.Nasdaq.Equity4.Rule4757
