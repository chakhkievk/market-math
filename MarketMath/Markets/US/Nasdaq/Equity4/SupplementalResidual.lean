import MarketMath.Markets.US.Nasdaq.Equity4.BookProcessing

/-!
# Nasdaq Equity 4, Rule 4702(b)(6)(A) and (B), post-execution residual

The local decision follows the execution decrement, with the security's operative
normal trading unit supplied. Participant cancellations and session-end events
have their own transitions.
-/

namespace MarketMath.Nasdaq.Equity4

universe q

inductive ResidualDisposition where
  | complete
  | cancelResidual
  | retainResidual

variable {Q : Type q} [LinearOrder Q] [Zero Q]

/-- Local disposition of a Supplemental Order at its post-execution boundary. -/
inductive SupplementalDisposition (remaining normalUnit : Q) : ResidualDisposition → Prop
  | complete (exhausted : remaining = 0) : SupplementalDisposition remaining normalUnit .complete
  | cancel (positive : 0 < remaining) (belowUnit : remaining < normalUnit) :
      SupplementalDisposition remaining normalUnit .cancelResidual
  | retain (positive : 0 < remaining) (atLeastUnit : normalUnit ≤ remaining) :
      SupplementalDisposition remaining normalUnit .retainResidual

theorem supplemental_disposition_total {remaining normalUnit : Q}
    (nonnegative : 0 ≤ remaining) :
    ∃ disposition, SupplementalDisposition remaining normalUnit disposition := by
  rcases lt_or_eq_of_le nonnegative with positive | exhausted
  · rcases lt_or_ge remaining normalUnit with belowUnit | atLeastUnit
    · exact ⟨.cancelResidual, .cancel positive belowUnit⟩
    · exact ⟨.retainResidual, .retain positive atLeastUnit⟩
  · exact ⟨.complete, .complete exhausted.symm⟩

theorem supplemental_disposition_unique {remaining normalUnit : Q}
    {left right : ResidualDisposition}
    (first : SupplementalDisposition remaining normalUnit left)
    (second : SupplementalDisposition remaining normalUnit right) : left = right := by
  cases first with
  | complete exhausted =>
    cases second with
    | complete => rfl
    | cancel positive _ => exact False.elim (ne_of_gt positive exhausted)
    | retain positive _ => exact False.elim (ne_of_gt positive exhausted)
  | cancel positive belowUnit =>
    cases second with
    | complete exhausted => exact False.elim (ne_of_gt positive exhausted)
    | cancel => rfl
    | retain _ atLeastUnit => exact False.elim (not_le_of_gt belowUnit atLeastUnit)
  | retain positive atLeastUnit =>
    cases second with
    | complete exhausted => exact False.elim (ne_of_gt positive exhausted)
    | cancel _ belowUnit => exact False.elim (not_le_of_gt belowUnit atLeastUnit)
    | retain => rfl

theorem supplemental_disposition_existsUnique {remaining normalUnit : Q}
    (nonnegative : 0 ≤ remaining) :
    ∃! disposition, SupplementalDisposition remaining normalUnit disposition := by
  obtain ⟨disposition, legal⟩ := supplemental_disposition_total (normalUnit := normalUnit) nonnegative
  exact ⟨disposition, legal, fun _ alternative => supplemental_disposition_unique alternative legal⟩

/-- The two clauses agree on which executions exhaust the order, in exact units. -/
theorem supplemental_complete_iff_full {Amount : Type q}
    [AddCancelCommMonoid Amount] [LinearOrder Amount]
    {fill : Rule4757.OrderDecrement Amount} {normalUnit : Amount}
    (decremented : Rule4757.decrement fill) :
    SupplementalDisposition fill.remaining normalUnit .complete ↔ fill.before = fill.executed := by
  constructor
  · intro disposition
    cases disposition with
    | complete exhausted => exact (Rule4757.decrement_full_iff decremented).mp exhausted
  · intro full
    exact .complete ((Rule4757.decrement_full_iff decremented).mpr full)

end MarketMath.Nasdaq.Equity4
