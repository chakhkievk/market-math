import MarketMath.Markets.US.Nasdaq.Equity4.CoreRefinement
import Mathlib.Tactic.Linarith

/-! # Lifting Nasdaq book steps to the universal market

`CoreRefinement` proves soundness: every universal step projects to an allowed Rule 4757
book step. This file proves the converse for every book action. Each allowed step
`bookRule (project s) book' action` is realised by a short universal history from `s`
whose projection is *exactly* `book'`:

* `checkLimit`: the empty history;
* `execute`: one universal trade, provided the two orders face each other and accept
  the price. This is the one piece of order data the quantity book does not record;
* `disposeSupplemental`: a cancel or nothing;
* `cancelSelfMatch`: one cancel, two partial cancels, or nothing, according to the AIQ
  strategy and age. Needs nonnegative remaining quantities;
* `cancelForIssuerAction`: one cancel per live affected order.

Together with soundness this shows that the Nasdaq quantity book is exactly the
universal market seen through `project`. Nothing in the Rule 4757 book relation goes
beyond, or falls short of, universal events.
-/

namespace MarketMath.Nasdaq.Equity4.CoreLifting

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement MarketMath.Nasdaq.Equity4.Rule4757

universe u v h a

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

abbrev CState (OrderId : Security → Type v) (Holder : Type h) (Asset : Type a) :=
  State (Sigma OrderId) Holder Asset ℚ

abbrev Book (OrderId : Security → Type v) := QuantityBook OrderId (Qty (Security := Security))

/-- A universal history from `state` whose projection is `target`. -/
def Lifts (state : CState OrderId Holder Asset) (target : Book OrderId) : Prop :=
  ∃ labels after, (universal (Sigma OrderId) Holder Asset ℚ).Executes state labels after ∧
    project after = target

theorem executes_append {S I O : Type*} {system : OpenSystem S I O} {a b c : S}
    {first second : List (I × O)}
    (h₁ : system.Executes a first b) (h₂ : system.Executes b second c) :
    system.Executes a (first ++ second) c := by
  induction h₁ with
  | nil => exact h₂
  | cons step _ ih => exact .cons step (ih h₂)

theorem lifts_refl {state : CState OrderId Holder Asset} {target : Book OrderId}
    (same : project state = target) : Lifts state target :=
  ⟨[], state, .nil _, same⟩

theorem lifts_step {state next : CState OrderId Holder Asset} {event} {target : Book OrderId}
    (step : state.Step event next) (rest : Lifts next target) : Lifts state target := by
  obtain ⟨labels, after, history, same⟩ := rest
  exact ⟨(event, ()) :: labels, after, .cons step history, same⟩

omit [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] in
/-- Two books that agree everywhere are equal. -/
theorem book_ext {first second : Book OrderId}
    (agree : ∀ id : Sigma OrderId, first id.1 id.2 = second id.1 id.2) : first = second := by
  funext security order
  exact agree ⟨security, order⟩

/-! ## Single-order changes -/

/-- If the target zeroes one order and agrees elsewhere, a cancel (or nothing) lifts it. -/
theorem lift_zero_at (state : CState OrderId Holder Asset) (target : Book OrderId)
    (id : Sigma OrderId) (zero : target id.1 id.2 = 0)
    (others : ∀ other : Sigma OrderId, other ≠ id →
      target other.1 other.2 = project state other.1 other.2) : Lifts state target := by
  by_cases live : id ∈ state.live
  · let next : CState OrderId Holder Asset := { state with live := state.live.erase id }
    refine lifts_step (event := .cancel id) (next := next) ⟨live, rfl⟩ (lifts_refl (book_ext ?_))
    intro other
    by_cases here : other = id
    · subst here; simp [project, next, zero]
    · rw [others other here]
      simp [project, next, Finset.mem_erase, here]
  · refine lifts_refl (book_ext ?_)
    intro other
    by_cases here : other = id
    · subst here; simp [project, live, zero]
    · exact (others other here).symm

/-- If the target lowers one order by a positive amount, to a nonnegative value, and agrees
elsewhere, a partial cancel lifts it. -/
theorem lift_reduce_at (state : CState OrderId Holder Asset) (target : Book OrderId)
    (id : Sigma OrderId) {amount : ℚ} (positive : 0 < amount)
    (debit : target id.1 id.2 + amount = project state id.1 id.2) (nonneg : 0 ≤ target id.1 id.2)
    (others : ∀ other : Sigma OrderId, other ≠ id →
      target other.1 other.2 = project state other.1 other.2) : Lifts state target := by
  have live : id ∈ state.live := by
    by_contra dead
    have : project state id.1 id.2 = 0 := by simp [project, dead]
    linarith
  have remaining : project state id.1 id.2 = state.remaining id := by simp [project, live]
  let next : CState OrderId Holder Asset :=
    { state with remaining := Function.update state.remaining id (state.remaining id - amount) }
  refine lifts_step (event := .reduce id amount) (next := next)
    ⟨live, positive, by linarith, rfl⟩ (lifts_refl (book_ext ?_))
  intro other
  by_cases here : other = id
  · subst here
    simp only [project, next, live, ite_true, Function.update_self]
    linarith
  · rw [others other here]
    simp [project, next, Function.update_of_ne here]

/-! ## Executions -/

theorem lift_trade (state : CState OrderId Holder Asset) (target : Book OrderId)
    {security : Security} {buyer seller : OrderId security} {price amount : ℚ}
    (distinct : buyer ≠ seller) (positive : 0 < amount)
    (buyerDebit : target security buyer + amount = project state security buyer)
    (sellerDebit : target security seller + amount = project state security seller)
    (buyerNonneg : 0 ≤ target security buyer) (sellerNonneg : 0 ≤ target security seller)
    (unchanged : unchangedOutside (project state) target {⟨security, buyer⟩, ⟨security, seller⟩})
    (faces : Core.Order.Opposes (state.order ⟨security, buyer⟩) (state.order ⟨security, seller⟩))
    (buyerAccepts : (state.order ⟨security, buyer⟩).Accepts price)
    (sellerAccepts : (state.order ⟨security, seller⟩).Accepts price) : Lifts state target := by
  have liveOf : ∀ order : OrderId security, target security order + amount = project state security order →
      0 ≤ target security order → (⟨security, order⟩ : Sigma OrderId) ∈ state.live := by
    intro order debit nonneg
    by_contra dead
    have : project state security order = 0 := by simp [project, dead]
    linarith
  have buyerLive := liveOf buyer buyerDebit buyerNonneg
  have sellerLive := liveOf seller sellerDebit sellerNonneg
  have pb : project state security buyer = state.remaining ⟨security, buyer⟩ := project_live buyerLive
  have ps : project state security seller = state.remaining ⟨security, seller⟩ := project_live sellerLive
  have sigmaNe : (⟨security, buyer⟩ : Sigma OrderId) ≠ ⟨security, seller⟩ :=
    fun same => distinct (eq_of_heq (Sigma.mk.inj_iff.mp same).2)
  refine lifts_step (event := .trade ⟨security, buyer⟩ ⟨security, seller⟩ price amount)
    ⟨buyerLive, sellerLive, sigmaNe,
      ⟨faces, positive, by simp only [State.tradeOf]; linarith, by simp only [State.tradeOf]; linarith,
        buyerAccepts, sellerAccepts⟩, rfl⟩ (lifts_refl (book_ext ?_))
  intro id
  by_cases isSeller : id = ⟨security, seller⟩
  · subst isSeller
    simp only [project, sellerLive, ite_true, Function.update_self]
    linarith
  · by_cases isBuyer : id = ⟨security, buyer⟩
    · subst isBuyer
      simp only [project, buyerLive, ite_true, Function.update_of_ne isSeller, Function.update_self]
      linarith
    · obtain ⟨sec, o⟩ := id
      rw [unchanged sec o (by simp [isBuyer, isSeller])]
      simp [project, Function.update_of_ne isSeller, Function.update_of_ne isBuyer]

/-! ## Mass cancellation -/

theorem cancels_execute_universal :
    ∀ (ids : List (Sigma OrderId)) (state : CState OrderId Holder Asset),
      ids.Nodup → (∀ id ∈ ids, id ∈ state.live) →
      ∃ after, (universal (Sigma OrderId) Holder Asset ℚ).Executes state
          (ids.map fun id => (.cancel id, ())) after ∧
        after.remaining = state.remaining ∧ ∀ id, id ∈ after.live ↔ id ∈ state.live ∧ id ∉ ids
  | [], state, _, _ => ⟨state, .nil state, rfl, fun id => by simp⟩
  | first :: rest, state, nodup, live => by
      obtain ⟨notInRest, restNodup⟩ := List.nodup_cons.mp nodup
      let next : CState OrderId Holder Asset := { state with live := state.live.erase first }
      have restLive : ∀ id ∈ rest, id ∈ next.live := by
        intro id mem
        exact Finset.mem_erase.mpr ⟨fun same => notInRest (same ▸ mem), live id (List.mem_cons_of_mem _ mem)⟩
      obtain ⟨after, history, sameRemaining, liveIff⟩ :=
        cancels_execute_universal rest next restNodup restLive
      refine ⟨after, .cons ⟨live first List.mem_cons_self, rfl⟩ history, sameRemaining, fun id => ?_⟩
      rw [liveIff id]
      simp only [next, Finset.mem_erase, List.mem_cons]
      tauto

open Classical in
theorem lift_cancel_set (state : CState OrderId Holder Asset) (target : Book OrderId)
    (affected : Set (Sigma OrderId))
    (zero : ∀ id ∈ affected, target id.1 id.2 = 0)
    (others : ∀ id ∉ affected, target id.1 id.2 = project state id.1 id.2) : Lifts state target := by
  let ids := (state.live.filter (· ∈ affected)).toList
  obtain ⟨after, history, sameRemaining, liveIff⟩ :=
    cancels_execute_universal ids state (Finset.nodup_toList _)
      (fun id mem => (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).1)
  refine ⟨_, after, history, book_ext fun id => ?_⟩
  have afterLive : id ∈ after.live ↔ id ∈ state.live ∧ id ∉ affected := by
    rw [liveIff id]
    simp [ids, Finset.mem_toList, Finset.mem_filter]
    tauto
  by_cases inAffected : id ∈ affected
  · rw [zero id inAffected]
    simp [project, afterLive, inAffected]
  · rw [others id inAffected]
    simp [project, afterLive, inAffected, sameRemaining]

/-! ## Every book action -/

/-- What lifting needs beyond the book step itself. -/
def LiftEvidence (state : CState OrderId Holder Asset) : BookAction OrderId (Qty (Security := Security)) → Prop
  | .execute (security := security) incoming resting _ price _ =>
      (Core.Order.Opposes (state.order ⟨security, incoming⟩) (state.order ⟨security, resting⟩) ∧
          (state.order ⟨security, incoming⟩).Accepts price ∧ (state.order ⟨security, resting⟩).Accepts price) ∨
        (Core.Order.Opposes (state.order ⟨security, resting⟩) (state.order ⟨security, incoming⟩) ∧
          (state.order ⟨security, resting⟩).Accepts price ∧ (state.order ⟨security, incoming⟩).Accepts price)
  | .cancelSelfMatch .. => state.WellFormed
  | _ => True

/-- **Completeness of the projection.** Every allowed Rule 4757 book step from the
projection of a universal state is the projection of a universal history. -/
theorem book_step_lifts (state : CState OrderId Holder Asset) {target : Book OrderId}
    {action : BookAction OrderId (Qty (Security := Security))}
    (step : bookRule (project state) target action) (evidence : LiftEvidence state action) :
    Lifts state target := by
  cases action with
  | checkLimit order entry rejected =>
      exact lifts_refl step.2.symm
  | execute incoming resting amount price supplemental =>
      obtain ⟨distinct, positive, incNonneg, resNonneg, incDebit, resDebit, _, unchanged⟩ := step
      rcases evidence with ⟨faces, incAccepts, resAccepts⟩ | ⟨faces, resAccepts, incAccepts⟩
      · exact lift_trade state target distinct positive incDebit resDebit incNonneg resNonneg
          unchanged faces incAccepts resAccepts
      · refine lift_trade state target (Ne.symm distinct) positive resDebit incDebit resNonneg incNonneg
          ?_ faces resAccepts incAccepts
        intro sec o notMem
        refine unchanged sec o ?_
        intro mem
        apply notMem
        rcases mem with h | h
        · exact Or.inr h
        · exact Or.inl h
  | disposeSupplemental order normalUnit disposition =>
      rename_i security
      obtain ⟨_, value, unchanged⟩ := step
      have others : ∀ other : Sigma OrderId, other ≠ ⟨security, order⟩ →
          target other.1 other.2 = project state other.1 other.2 := fun other ne =>
        (unchanged other.1 other.2 ne).trans rfl
      cases disposition with
      | cancelResidual => exact lift_zero_at state target ⟨security, order⟩ value others
      | complete | retainResidual =>
          refine lifts_refl (book_ext fun id => ?_)
          by_cases here : id = ⟨security, order⟩
          · subst here; exact value.symm
          · exact (others id here).symm
  | cancelSelfMatch incoming resting strategy age =>
      rename_i security
      obtain ⟨distinct, action, _, effect, unchanged⟩ := step
      have sigmaNe : (⟨security, incoming⟩ : Sigma OrderId) ≠ ⟨security, resting⟩ :=
        fun same => distinct (eq_of_heq (Sigma.mk.inj_iff.mp same).2)
      have outside : ∀ other : Sigma OrderId, other ≠ ⟨security, incoming⟩ → other ≠ ⟨security, resting⟩ →
          target other.1 other.2 = project state other.1 other.2 := fun other n₁ n₂ =>
        unchanged other.1 other.2 (by simp [n₁, n₂])
      have nonneg : ∀ order : OrderId security, 0 ≤ project state security order := by
        intro order
        by_cases live : (⟨security, order⟩ : Sigma OrderId) ∈ state.live
        · rw [project_live live]; exact evidence _ live
        · simp [project, live]
      cases action with
      | decrementBoth =>
          obtain ⟨incDebit, resDebit⟩ := effect
          set removed := min (project state security incoming) (project state security resting)
            with hremoved
          have removedNonneg : 0 ≤ removed := le_min (nonneg _) (nonneg _)
          change target security incoming + removed = project state security incoming at incDebit
          change target security resting + removed = project state security resting at resDebit
          rcases removedNonneg.lt_or_eq with positive | zero
          · -- Reduce the incoming order, then the resting order.
            let middle : Book OrderId := fun sec o =>
              if (⟨sec, o⟩ : Sigma OrderId) = ⟨security, incoming⟩ then target sec o else project state sec o
            have middleInc : middle security incoming = target security incoming := by simp [middle]
            have middleRes : middle security resting = project state security resting := by
              simp [middle, Ne.symm sigmaNe]
            have incTargetNonneg : 0 ≤ target security incoming := by
              have := min_le_left (project state security incoming) (project state security resting)
              linarith
            have resTargetNonneg : 0 ≤ target security resting := by
              have := min_le_right (project state security incoming) (project state security resting)
              linarith
            obtain ⟨labels₁, mid, history₁, projected₁⟩ :=
              lift_reduce_at state middle ⟨security, incoming⟩ positive (by rw [middleInc]; linarith)
                (by rw [middleInc]; exact incTargetNonneg)
                (fun other ne => by simp [middle, ne])
            have second : Lifts mid target := by
              refine lift_reduce_at mid target ⟨security, resting⟩ positive ?_ resTargetNonneg ?_
              · show target security resting + removed = project mid security resting
                rw [projected₁, middleRes]; linarith
              · intro other ne
                rw [projected₁]
                by_cases isInc : other = ⟨security, incoming⟩
                · subst isInc; simp [middle]
                · simp only [middle, isInc, ite_false]
                  exact outside other isInc ne
            obtain ⟨labels₂, after, history₂, projected₂⟩ := second
            exact ⟨labels₁ ++ labels₂, after, executes_append history₁ history₂, projected₂⟩
          · refine lifts_refl (book_ext fun id => ?_)
            by_cases isInc : id = ⟨security, incoming⟩
            · subst isInc; rw [← zero] at incDebit; linarith
            · by_cases isRes : id = ⟨security, resting⟩
              · subst isRes; rw [← zero] at resDebit; linarith
              · exact (outside id isInc isRes).symm
      | cancelOldest | cancelNewest =>
          cases age <;> simp only [cancellationEffect] at effect
          all_goals first
            | (obtain ⟨zeroInc, keepRes⟩ := effect
               refine lift_zero_at state target ⟨security, incoming⟩ zeroInc fun other ne => ?_
               by_cases isRes : other = ⟨security, resting⟩
               · subst isRes; exact keepRes
               · exact outside other ne isRes)
            | (obtain ⟨keepInc, zeroRes⟩ := effect
               refine lift_zero_at state target ⟨security, resting⟩ zeroRes fun other ne => ?_
               by_cases isInc : other = ⟨security, incoming⟩
               · subst isInc; exact keepInc
               · exact outside other isInc ne)
  | cancelForIssuerAction affected =>
      obtain ⟨zero, unchanged⟩ := step
      exact lift_cancel_set state target affected (fun id mem => zero id.1 id.2 mem)
        (fun id notMem => unchanged id.1 id.2 notMem)

end MarketMath.Nasdaq.Equity4.CoreLifting
