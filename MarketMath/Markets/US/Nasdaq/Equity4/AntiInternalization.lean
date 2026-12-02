import MarketMath.Markets.US.Nasdaq.Equity4.BookProcessing

/-! Equity 4 Rule 4757(a)(4), order instructions and cancellation upon activation. -/

namespace MarketMath.Nasdaq.Equity4.Rule4757

inductive CancellationStrategy
  | decrementBoth
  | cancelOldest
  | cancelNewest

inductive AIQStrategy
  | direct (strategy : CancellationStrategy)
  | useRemover
  | disabled

/-- The resting order can defer to the remover; a remover must name an action. -/
def AIQStrategy.incomingAction : AIQStrategy → Option CancellationStrategy
  | .direct strategy => some strategy
  | .useRemover | .disabled => none

/-- Absence inherits the configured default. A present Disabled overrides it. -/
def effectiveAIQStrategy (orderLevel : Option AIQStrategy) (defaultStrategy : AIQStrategy) :
    AIQStrategy :=
  orderLevel.getD defaultStrategy

inductive AIQLevel
  | mpid
  | organization
  | affiliate
  | portGroup

/-- Necessary cross-order level condition. Matching identities, actual group
configuration and option applicability are separately determined. -/
def compatibleAIQLevels (incoming resting : AIQLevel) (crossLevelOverride : Bool) : Prop :=
  incoming = resting ∨ crossLevelOverride = true

theorem use_remover_cannot_trigger_as_incoming (action : CancellationStrategy) :
    AIQStrategy.useRemover.incomingAction ≠ some action := by
  intro h
  change (none : Option CancellationStrategy) = some action at h
  cases h

theorem without_override_levels_must_agree {incoming resting : AIQLevel}
    (allowed : compatibleAIQLevels incoming resting false) : incoming = resting := by
  rcases allowed with equal | impossible
  · exact equal
  · cases impossible

/-- Order age for the purpose of this interaction, supplied by the processing
evidence. The public timestamp alone need not identify the older order. -/
inductive OlderOrder
  | incoming
  | resting

universe q

structure OrderAmounts (Q : Type q) where
  incoming : Q
  resting : Q

/-- Removal of shares by anti-internalization, before any separate event.
The retention equations account for both orders without treating removal as a fill. -/
def cancellationEffect {Q : Type q} [LinearOrder Q] [Add Q] [Zero Q]
    (strategy : CancellationStrategy) (age : OlderOrder)
    (before after : OrderAmounts Q) : Prop :=
  match strategy, age with
  | .decrementBoth, _ =>
    let removed := min before.incoming before.resting
    Debits before.incoming removed after.incoming ∧ Debits before.resting removed after.resting
  | .cancelOldest, .incoming | .cancelNewest, .resting =>
    after.incoming = 0 ∧ after.resting = before.resting
  | .cancelOldest, .resting | .cancelNewest, .incoming =>
    after.incoming = before.incoming ∧ after.resting = 0

theorem decrement_both_extinguishes_equal_sizes {Q : Type q}
    [LinearOrder Q] [AddCancelCommMonoid Q]
    {before after : OrderAmounts Q} {age : OlderOrder}
    (effect : cancellationEffect .decrementBoth age before after)
    (same : before.incoming = before.resting) : after.incoming = 0 ∧ after.resting = 0 := by
  change Debits before.incoming (min before.incoming before.resting) after.incoming ∧
    Debits before.resting (min before.incoming before.resting) after.resting at effect
  rw [same, min_self] at effect
  exact ⟨(Debits.remaining_zero_iff effect.1).2 rfl,
    (Debits.remaining_zero_iff effect.2).2 rfl⟩

theorem cancellation_effect_unique {Q : Type q} [LinearOrder Q] [AddCancelCommMonoid Q]
    {strategy : CancellationStrategy} {age : OlderOrder} {before left right : OrderAmounts Q}
    (leftEffect : cancellationEffect strategy age before left)
    (rightEffect : cancellationEffect strategy age before right) : left = right := by
  cases left with
  | mk leftIn leftRest =>
    cases right with
    | mk rightIn rightRest =>
      have fields (sameIn : leftIn = rightIn) (sameRest : leftRest = rightRest) :
          (⟨leftIn, leftRest⟩ : OrderAmounts Q) = ⟨rightIn, rightRest⟩ := by
        cases sameIn
        cases sameRest
        rfl
      cases strategy with
      | decrementBoth =>
        exact fields (Debits.remaining_unique leftEffect.1 rightEffect.1)
          (Debits.remaining_unique leftEffect.2 rightEffect.2)
      | cancelOldest =>
        cases age <;> exact fields (leftEffect.1.trans rightEffect.1.symm)
          (leftEffect.2.trans rightEffect.2.symm)
      | cancelNewest =>
        cases age <;> exact fields (leftEffect.1.trans rightEffect.1.symm)
          (leftEffect.2.trans rightEffect.2.symm)

end MarketMath.Nasdaq.Equity4.Rule4757
