import MarketMath.Markets.US.Nasdaq.Equity4.CoreLifting
import MarketMath.Examples.NasdaqRefinement

/-! # Witness: a Nasdaq execution lifts back to the universal market

The execution of three shares between the bid and offer of `NasdaqRefinement.book` is an
allowed Rule 4757 book step from the projected book. `book_step_lifts` turns it back
into a universal history with exactly that projection, so its hypotheses have a model.
-/

namespace MarketMath.Examples.NasdaqLifting

open MarketMath.Core MarketMath.Nasdaq.Equity4 MarketMath.Nasdaq.Equity4.CoreRefinement
open MarketMath.Nasdaq.Equity4.CoreLifting MarketMath.Examples.NasdaqRefinement

theorem nasdaq_execution_lifts :
    ∃ target : Book (fun _ : Unit => ℕ),
      bookRule (project book) target (.execute (security := ()) (0 : ℕ) (1 : ℕ) 3 (19 / 2) none) ∧
        Lifts book target := by
  obtain ⟨next, step⟩ := nasdaq_trade_is_possible
  have rule := trade_projects_to_execute step.1 (incoming := (0 : ℕ)) (resting := (1 : ℕ))
    (Or.inl ⟨rfl, rfl⟩)
  refine ⟨project next, rule, book_step_lifts book rule (Or.inl ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩)⟩ <;>
    norm_num [book, bid, ask, Core.Order.Accepts]

end MarketMath.Examples.NasdaqLifting
