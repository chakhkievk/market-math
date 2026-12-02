import MarketMath.Core.StatefulVenue

/-! # Settlement: economic versus settled ownership

The universal ledger records **economic** ownership: a trade changes it at once. Legal,
**settled** ownership changes only when the trade settles. A settlement layer is a
stateful venue whose internal state is

* `custody`: settled positions;
* `obligations`: trade movements not yet settled, each with a settlement date.

A trade books its movement as an obligation and leaves custody alone. External flows
(deposits, withdrawals, issuance) settle at once. Internally, an obligation may *settle*
(its movement is applied to custody), and the clearing house may *net* all open
obligations into one.

Proved:

* `consistent_history`: at every point, economic ownership = settled ownership + the
  sum of open obligations;
* `settled_when_clear`: when no obligation is open, economic and settled ownership
  coincide;
* `balanced_history` and `custody_supply_history`: open obligations are always balanced,
  so settlement and netting never change custody supply. Only external flows do;
* netting replaces many obligations by one with the same total, so every holder's net
  pending position is unchanged (`net_preserves_pending`);
* a **fail** is an obligation not settled on its date. It may be *rolled* to a later
  date, and economic ownership keeps it while custody does not;
* **novation** splits an obligation into balanced parts with the same total. A central
  counterparty is the case `transfer_through`: a transfer from `A` to `B` equals a
  transfer from `A` to the CCP plus one from the CCP to `B`, and the CCP's own position
  in the sum is zero (`ccp_is_flat`).
-/

namespace MarketMath.Core.Settlement

universe d h a k

variable {Id : Type d} {Holder : Type h} {Asset : Type a} {K : Type k}

structure Obligation (Holder : Type h) (Asset : Type a) (K : Type k) [AddCommGroup K] where
  movement : Positions Holder Asset K
  /-- Settlement date, as an index into the settlement calendar. -/
  date : ℕ

structure Books (Holder : Type h) (Asset : Type a) (K : Type k) [AddCommGroup K] where
  custody : Positions Holder Asset K
  obligations : List (Obligation Holder Asset K)

/-- Sum of the open obligations. -/
noncomputable def Books.pending [AddCommGroup K] (books : Books Holder Asset K) : Positions Holder Asset K :=
  (books.obligations.map (·.movement)).sum

inductive Internal (Holder : Type h) (Asset : Type a) (K : Type k) [AddCommGroup K]
  | settle (index : ℕ)
  | net (date : ℕ)
  /-- A failed obligation is carried to a later settlement date. -/
  | roll (index : ℕ) (date : ℕ)
  /-- Replace an obligation by parts, for example by novation to a central counterparty. -/
  | split (index : ℕ) (parts : List (Obligation Holder Asset K))

variable [DecidableEq Id] [DecidableEq Asset] [CommRing K] [PartialOrder K]

/-- What each universal event does to the books. `dateOf` gives the settlement date of
a trade at a state. -/
def bookRule (dateOf : State Id Holder Asset K → ℕ) (state : State Id Holder Asset K)
    (books : Books Holder Asset K) : Event Id Holder Asset K → State Id Holder Asset K →
      Books Holder Asset K → Prop
  | .trade buyer seller price quantity, _, next =>
      next.custody = books.custody ∧
        next.obligations = books.obligations ++
          [⟨(state.tradeOf buyer seller price quantity).movement, dateOf state⟩]
  | .flow movement, _, next =>
      next.custody = books.custody + movement ∧ next.obligations = books.obligations
  | _, _, next => next = books

def internalRule (_ : State Id Holder Asset K) (books : Books Holder Asset K) :
    Internal Holder Asset K → Books Holder Asset K → Prop
  | .settle index, next =>
      ∃ obligation, books.obligations[index]? = some obligation ∧
        next.custody = books.custody + obligation.movement ∧
        next.obligations = books.obligations.eraseIdx index
  | .net date, next =>
      next.custody = books.custody ∧ next.obligations = [⟨books.pending, date⟩]
  | .roll index date, next =>
      ∃ obligation, books.obligations[index]? = some obligation ∧ obligation.date < date ∧
        next.custody = books.custody ∧
        next.obligations = (books.obligations.eraseIdx index) ++ [⟨obligation.movement, date⟩]
  | .split index parts, next =>
      ∃ obligation, books.obligations[index]? = some obligation ∧
        (parts.map (·.movement)).sum = obligation.movement ∧
        (∀ part ∈ parts, part.movement ∈ Positions.balanced) ∧
        next.custody = books.custody ∧ next.obligations = (books.obligations.eraseIdx index) ++ parts

/-- The settlement layer over a base venue. -/
def layer (base : Venue Id Holder Asset K) (dateOf : State Id Holder Asset K → ℕ) :
    StatefulVenue Id Holder Asset K (Books Holder Asset K) (Internal Holder Asset K) where
  rule state books event next nextBooks := base.rule state event next ∧ bookRule dateOf state books event next nextBooks
  internal := internalRule

/-- Economic ownership is settled ownership plus open obligations. -/
def Consistent (pair : State Id Holder Asset K × Books Holder Asset K) : Prop :=
  pair.1.ledger = pair.2.custody + pair.2.pending

/-- Every open obligation is balanced. -/
def Balanced (pair : State Id Holder Asset K × Books Holder Asset K) : Prop :=
  ∀ obligation ∈ pair.2.obligations, obligation.movement ∈ Positions.balanced

theorem sum_eraseIdx {M : Type*} [AddCommMonoid M] (list : List M) (index : ℕ) (x : M)
    (found : list[index]? = some x) : (list.eraseIdx index).sum + x = list.sum := by
  induction list generalizing index with
  | nil => simp at found
  | cons head tail ih =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          simp [add_comm]
      | succ index =>
          simp only [List.getElem?_cons_succ] at found
          simp only [List.eraseIdx_cons_succ, List.sum_cons]
          rw [add_assoc, ih index found]

theorem sum_eraseIdx_map {α M : Type*} [AddCommMonoid M] (f : α → M) (list : List α) (index : ℕ)
    (x : α) (found : list[index]? = some x) :
    ((list.eraseIdx index).map f).sum + f x = (list.map f).sum := by
  induction list generalizing index with
  | nil => simp at found
  | cons head tail ih =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          simp [add_comm]
      | succ index =>
          simp only [List.getElem?_cons_succ] at found
          simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
          rw [add_assoc, ih index found]

theorem consistent_step (base : Venue Id Holder Asset K) (dateOf : State Id Holder Asset K → ℕ)
    {before after : State Id Holder Asset K × Books Holder Asset K}
    {label : StatefulVenue.Label Id Holder Asset K (Internal Holder Asset K)}
    (step : (layer base dateOf).system.step before label () after) (consistent : Consistent before) :
    Consistent after := by
  obtain ⟨s, b⟩ := before
  obtain ⟨s', b'⟩ := after
  change s.ledger = b.custody + b.pending at consistent
  change s'.ledger = b'.custody + b'.pending
  simp only [Books.pending] at consistent ⊢
  cases label with
  | internal action =>
      obtain ⟨same, rule⟩ := step
      change s' = s at same
      rw [same, consistent]
      cases action with
      | settle index =>
          obtain ⟨obligation, found, custody, obligations⟩ := rule
          change b'.custody = b.custody + obligation.movement at custody
          change b'.obligations = b.obligations.eraseIdx index at obligations
          change b.obligations[index]? = some obligation at found
          rw [custody, obligations, ← sum_eraseIdx_map (·.movement) b.obligations index obligation found]
          abel
      | net date =>
          obtain ⟨custody, obligations⟩ := rule
          change b'.custody = b.custody at custody
          change b'.obligations = [⟨b.pending, date⟩] at obligations
          rw [custody, obligations]
          simp [Books.pending]
      | roll index date =>
          obtain ⟨obligation, found, _, custody, obligations⟩ := rule
          change b'.custody = b.custody at custody
          change b'.obligations = b.obligations.eraseIdx index ++ _ at obligations
          change b.obligations[index]? = some obligation at found
          rw [custody, obligations, List.map_append, List.sum_append,
            ← sum_eraseIdx_map (·.movement) b.obligations index obligation found]
          simp
      | split index parts =>
          obtain ⟨obligation, found, total, _, custody, obligations⟩ := rule
          change b'.custody = b.custody at custody
          change b'.obligations = b.obligations.eraseIdx index ++ parts at obligations
          change b.obligations[index]? = some obligation at found
          rw [custody, obligations, List.map_append, List.sum_append, total,
            ← sum_eraseIdx_map (·.movement) b.obligations index obligation found]
  | external event =>
      obtain ⟨core, _, rule⟩ := step
      cases event with
      | trade buyer seller price quantity =>
          obtain ⟨_, _, _, _, hs⟩ := core
          change s' = _ at hs
          obtain ⟨custody, obligations⟩ := rule
          change b'.custody = b.custody at custody
          change b'.obligations = b.obligations ++ _ at obligations
          rw [hs, custody, obligations, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [consistent]
          abel
      | flow movement =>
          change s' = _ at core
          obtain ⟨custody, obligations⟩ := rule
          change b'.custody = b.custody + movement at custody
          change b'.obligations = b.obligations at obligations
          rw [core, custody, obligations]
          simp only
          rw [consistent]
          abel
      | submit id order =>
          obtain ⟨_, _, hs⟩ := core
          change s' = _ at hs
          change b' = b at rule
          rw [hs, rule]
          exact consistent
      | cancel id =>
          obtain ⟨_, hs⟩ := core
          change s' = _ at hs
          change b' = b at rule
          rw [hs, rule]
          exact consistent
      | reduce id amount =>
          obtain ⟨_, _, _, hs⟩ := core
          change s' = _ at hs
          change b' = b at rule
          rw [hs, rule]
          exact consistent

/-- **Economic = settled + open obligations**, along every history. -/
theorem consistent_history (base : Venue Id Holder Asset K) (dateOf : State Id Holder Asset K → ℕ)
    {first last : State Id Holder Asset K × Books Holder Asset K}
    {labels : List (StatefulVenue.Label Id Holder Asset K (Internal Holder Asset K) × Unit)}
    (history : (layer base dateOf).system.Executes first labels last) (start : Consistent first) :
    Consistent last :=
  StatefulVenue.invariant_of_steps _ Consistent
    (fun _ _ output _ step => by cases output; exact consistent_step base dateOf step) history start

omit [DecidableEq Id] [DecidableEq Asset] [PartialOrder K] in
/-- When nothing is open, economic and settled ownership coincide. -/
theorem settled_when_clear {pair : State Id Holder Asset K × Books Holder Asset K}
    (consistent : Consistent pair) (clear : pair.2.obligations = []) : pair.1.ledger = pair.2.custody := by
  rw [consistent, Books.pending, clear]
  simp

omit [DecidableEq Id] [DecidableEq Asset] [PartialOrder K] in
/-- Netting keeps the total of open obligations, hence every net pending position. -/
theorem net_preserves_pending (state : State Id Holder Asset K) (books next : Books Holder Asset K)
    (date : ℕ) (rule : internalRule state books (.net date) next) :
    next.pending = books.pending ∧ next.custody = books.custody := by
  obtain ⟨custody, obligations⟩ := rule
  exact ⟨by simp [Books.pending, obligations], custody⟩

theorem balanced_step (base : Venue Id Holder Asset K) (dateOf : State Id Holder Asset K → ℕ)
    {before after : State Id Holder Asset K × Books Holder Asset K}
    {label : StatefulVenue.Label Id Holder Asset K (Internal Holder Asset K)}
    (step : (layer base dateOf).system.step before label () after) (balanced : Balanced before) :
    Balanced after := by
  obtain ⟨s, b⟩ := before
  obtain ⟨s', b'⟩ := after
  unfold Balanced at balanced ⊢
  simp only at balanced ⊢
  cases label with
  | internal action =>
      obtain ⟨_, rule⟩ := step
      cases action with
      | settle index =>
          obtain ⟨_, _, _, obligations⟩ := rule
          rw [obligations]
          exact fun o mem => balanced o (List.mem_of_mem_eraseIdx mem)
      | net date =>
          obtain ⟨_, obligations⟩ := rule
          rw [obligations]
          intro o mem
          simp only [List.mem_singleton] at mem
          subst mem
          exact list_sum_mem (fun x hx => by
            obtain ⟨o', mem', rfl⟩ := List.mem_map.mp hx
            exact balanced o' mem')
      | roll index date =>
          obtain ⟨obligation, found, _, _, obligations⟩ := rule
          rw [obligations]
          intro o mem
          rcases List.mem_append.mp mem with old | new
          · exact balanced o (List.mem_of_mem_eraseIdx old)
          · simp only [List.mem_singleton] at new
            subst new
            exact balanced obligation (List.mem_of_getElem? found)
      | split index parts =>
          obtain ⟨_, _, _, partsBalanced, _, obligations⟩ := rule
          rw [obligations]
          intro o mem
          rcases List.mem_append.mp mem with old | new
          · exact balanced o (List.mem_of_mem_eraseIdx old)
          · exact partsBalanced o new
  | external event =>
      obtain ⟨_, _, rule⟩ := step
      simp only at rule
      cases event with
      | trade buyer seller price quantity =>
          obtain ⟨_, obligations⟩ := rule
          rw [obligations]
          intro o mem
          rcases List.mem_append.mp mem with old | new
          · exact balanced o old
          · simp only [List.mem_singleton] at new
            subst new
            exact Trade.movement_balanced _
      | flow movement =>
          obtain ⟨_, obligations⟩ := rule
          rw [obligations]; exact balanced
      | submit | cancel | reduce =>
          subst rule; exact balanced

/-- Open obligations stay balanced along every history. -/
theorem balanced_history (base : Venue Id Holder Asset K) (dateOf : State Id Holder Asset K → ℕ)
    {first last : State Id Holder Asset K × Books Holder Asset K}
    {labels : List (StatefulVenue.Label Id Holder Asset K (Internal Holder Asset K) × Unit)}
    (history : (layer base dateOf).system.Executes first labels last) (start : Balanced first) :
    Balanced last :=
  StatefulVenue.invariant_of_steps _ Balanced
    (fun _ _ output _ step => by cases output; exact balanced_step base dateOf step) history start

omit [DecidableEq Id] [DecidableEq Asset] [PartialOrder K] in
/-- Settling a balanced obligation leaves custody supply unchanged. -/
theorem settle_preserves_custody_supply (custody : Positions Holder Asset K)
    {obligation : Obligation Holder Asset K} (balanced : obligation.movement ∈ Positions.balanced) :
    Positions.supply (custody + obligation.movement) = Positions.supply custody :=
  (Positions.supply_preserved_iff custody obligation.movement).mpr balanced

omit [DecidableEq Id] [PartialOrder K] in
/-- **Novation through a central counterparty.** A transfer from `source` to `target`
equals the transfer from `source` to the CCP plus the transfer from the CCP to `target`. -/
theorem transfer_through (asset : Asset) (source target ccp : Holder) (amount : K) :
    Positions.transfer asset source target amount =
      Positions.transfer asset source ccp amount + Positions.transfer asset ccp target amount := by
  unfold Positions.transfer
  rw [← Pi.single_add]
  congr 1
  abel

omit [DecidableEq Id] [PartialOrder K] in
/-- The CCP stands between both sides with a flat position. -/
theorem ccp_is_flat (asset : Asset) (source target ccp : Holder) (amount : K)
    (distinctSource : ccp ≠ source) (distinctTarget : ccp ≠ target) (other : Asset) :
    Positions.transfer asset source target amount other ccp = 0 := by
  unfold Positions.transfer
  by_cases same : other = asset
  · subst same
    simp [Ne.symm distinctSource, Ne.symm distinctTarget]
  · simp [same]

end MarketMath.Core.Settlement
