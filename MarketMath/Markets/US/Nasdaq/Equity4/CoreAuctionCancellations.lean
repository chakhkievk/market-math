import MarketMath.Markets.US.Nasdaq.Equity4.CoreAuction
import MarketMath.Markets.US.Nasdaq.Equity4.AuctionClosing

/-! # Failed-opening and closing-contingency cancellations

Two Nasdaq auction outcomes cancel a defined set of orders at once:

* a failed Opening Price Test cancels the opening-protected and opening-imbalance-only
  interest (`Auction.FailedOpening.cancellationApplies`);
* a closing contingency decision cancels designated close interest residing in Nasdaq
  (`ClosingContingency.Cancellation`).

Neither is a new kind of universal event. Each is a run of ordinary universal
cancellations, one per live order in scope. This file proves, for any scope predicate:

* the run always executes on the Nasdaq auction venue (`scoped_cancellation_realised`);
* on the projected Rule 4757 book every order in scope ends at zero, every other order
  of the security is unchanged, and other securities are untouched. These are exactly
  the book clauses of `FailedOpening.bookStep` and `Cancellation.bookStep`, in rational
  form (`failed_opening_realised`, `contingency_cancellation_realised`).

The pricing and decision-validity clauses of those book steps are inputs. They are not
book effects, so they are carried as hypotheses by the caller.
-/

namespace MarketMath.Nasdaq.Equity4.CoreAuctionCancellations

open MarketMath.Core MarketMath.Nasdaq.Equity4.CoreRefinement MarketMath.Nasdaq.Equity4.CoreVenue
open MarketMath.Nasdaq.Equity4.CoreAuction

universe u v h a d

variable {Security : Type u} {OrderId : Security → Type v} {Holder : Type h} {Asset : Type a}
variable {Day : Type d}
variable [DecidableEq Security] [∀ security, DecidableEq (OrderId security)] [DecidableEq Asset]

/-- Universal cancellation labels for a list of orders of one security. -/
def cancelLabels (security : Security) :
    List (OrderId security) → List (CEvent OrderId Holder Asset × Unit)
  | [] => []
  | order :: rest => (.cancel ⟨security, order⟩, ()) :: cancelLabels security rest

/-- The cancellations execute and remove exactly the listed orders from the live set. -/
theorem cancels_execute (env : AuctionEnvironment OrderId Holder Asset Day) (security : Security) :
    ∀ (orders : List (OrderId security)) (before : CState OrderId Holder Asset),
      orders.Nodup → (∀ order ∈ orders, (⟨security, order⟩ : Sigma OrderId) ∈ before.live) →
      ∃ after, (withCrosses env).system.Executes before (cancelLabels security orders) after ∧
        after.remaining = before.remaining ∧
        ∀ id : Sigma OrderId, id ∈ after.live ↔
          id ∈ before.live ∧ ∀ order ∈ orders, id ≠ ⟨security, order⟩
  | [], before, _, _ => ⟨before, .nil before, rfl, fun id => by simp⟩
  | order :: rest, before, nodup, live => by
      obtain ⟨notInRest, restNodup⟩ := List.nodup_cons.mp nodup
      let next : CState OrderId Holder Asset := { before with live := before.live.erase ⟨security, order⟩ }
      have step : (withCrosses env).system.step before (.cancel ⟨security, order⟩) () next :=
        ⟨⟨live order List.mem_cons_self, rfl⟩, trivial, trivial⟩
      have restLive : ∀ other ∈ rest, (⟨security, other⟩ : Sigma OrderId) ∈ next.live := by
        intro other mem
        have ne : (⟨security, other⟩ : Sigma OrderId) ≠ ⟨security, order⟩ := by
          intro same
          exact notInRest (eq_of_heq (Sigma.mk.inj_iff.mp same).2 ▸ mem)
        exact Finset.mem_erase.mpr ⟨ne, live other (List.mem_cons_of_mem _ mem)⟩
      obtain ⟨after, history, sameRemaining, liveIff⟩ :=
        cancels_execute env security rest next restNodup restLive
      refine ⟨after, .cons step history, sameRemaining, fun id => ?_⟩
      rw [liveIff id]
      simp only [next, Finset.mem_erase, List.mem_cons, forall_eq_or_imp]
      tauto

/-- **Scoped mass cancellation.** For any scope, cancelling the live orders in scope
zeroes exactly those orders on the projected book and leaves everything else alone. -/
theorem scoped_cancellation_realised (env : AuctionEnvironment OrderId Holder Asset Day)
    {security : Security} (inScope : OrderId security → Prop) (before : CState OrderId Holder Asset)
    (orders : List (OrderId security)) (nodup : orders.Nodup)
    (enumerates : ∀ order, order ∈ orders ↔ inScope order ∧ (⟨security, order⟩ : Sigma OrderId) ∈ before.live) :
    ∃ after, (withCrosses env).system.Executes before (cancelLabels security orders) after ∧
      (∀ order, inScope order → project after security order = 0) ∧
      (∀ order, ¬ inScope order → project after security order = project before security order) ∧
      unchangedOutside (project before) (project after) {key : Sigma OrderId | key.1 = security} := by
  obtain ⟨after, history, sameRemaining, liveIff⟩ :=
    cancels_execute env security orders before nodup (fun order mem => ((enumerates order).mp mem).2)
  refine ⟨after, history, ?_, ?_, ?_⟩
  · intro order withinScope
    have notLive : (⟨security, order⟩ : Sigma OrderId) ∉ after.live := by
      rw [liveIff]
      rintro ⟨wasLive, others⟩
      exact others order ((enumerates order).mpr ⟨withinScope, wasLive⟩) rfl
    simp [project, notLive]
  · intro order outOfScope
    have same : (⟨security, order⟩ : Sigma OrderId) ∈ after.live ↔
        (⟨security, order⟩ : Sigma OrderId) ∈ before.live := by
      rw [liveIff]
      constructor
      · exact fun h => h.1
      · intro wasLive
        refine ⟨wasLive, fun other mem eq => ?_⟩
        have : order = other := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
        subst this
        exact outOfScope ((enumerates order).mp mem).1
    simp only [project, same, sameRemaining]
  · intro other order notSecurity
    have ne : other ≠ security := notSecurity
    have same : (⟨other, order⟩ : Sigma OrderId) ∈ after.live ↔
        (⟨other, order⟩ : Sigma OrderId) ∈ before.live := by
      rw [liveIff]
      constructor
      · exact fun h => h.1
      · exact fun wasLive => ⟨wasLive, fun _ _ eq => ne (Sigma.mk.inj_iff.mp eq).1⟩
    simp only [project, same, sameRemaining]

/-- The book clauses of `Auction.FailedOpening.bookStep` are realised by universal
cancellations of the applicable live interest. -/
theorem failed_opening_realised (env : AuctionEnvironment OrderId Holder Asset Day)
    {security : Security} (failure : Auction.FailedOpening (OrderId security))
    (before : CState OrderId Holder Asset) (orders : List (OrderId security)) (nodup : orders.Nodup)
    (enumerates : ∀ order, order ∈ orders ↔
      failure.cancellationApplies order ∧ (⟨security, order⟩ : Sigma OrderId) ∈ before.live) :
    ∃ after, (withCrosses env).system.Executes before (cancelLabels security orders) after ∧
      (∀ order, failure.cancellationApplies order → project after security order = 0) ∧
      (∀ order, ¬ failure.cancellationApplies order →
        project after security order = project before security order) ∧
      unchangedOutside (project before) (project after) {key : Sigma OrderId | key.1 = security} :=
  scoped_cancellation_realised env failure.cancellationApplies before orders nodup enumerates

/-- The book clauses of `ClosingContingency.Cancellation.bookStep` are realised by
universal cancellations of the designated close interest. -/
theorem contingency_cancellation_realised (env : AuctionEnvironment OrderId Holder Asset Day)
    {security : Security} (action : ClosingContingency.Cancellation (OrderId security))
    (before : CState OrderId Holder Asset) (orders : List (OrderId security)) (nodup : orders.Nodup)
    (enumerates : ∀ order, order ∈ orders ↔
      action.designatedCloseInterestResidingInNasdaq order ∧
        (⟨security, order⟩ : Sigma OrderId) ∈ before.live) :
    ∃ after, (withCrosses env).system.Executes before (cancelLabels security orders) after ∧
      (∀ order, action.designatedCloseInterestResidingInNasdaq order → project after security order = 0) ∧
      (∀ order, ¬ action.designatedCloseInterestResidingInNasdaq order →
        project after security order = project before security order) ∧
      unchangedOutside (project before) (project after) {key : Sigma OrderId | key.1 = security} :=
  scoped_cancellation_realised env action.designatedCloseInterestResidingInNasdaq before orders nodup
    enumerates

end MarketMath.Nasdaq.Equity4.CoreAuctionCancellations
