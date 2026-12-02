import MarketMath.Core.Agents

/-! # Witness: a polynomial-time agent computed by an explicit Turing machine

`drain` is a two-stack Mathlib `FinTM2` machine. It pops its input stack one symbol per
step and halts with an empty output stack, in exactly `n + 1` steps on an input of
length `n` (`drain_runs`). It computes the program of the agent that never acts, with
observation histories encoded as one symbol per observation. So `PolyTimeAgent` is
satisfied by an actual machine with the linear bound `X + 1` (`silent_is_polyTime`).
-/

namespace MarketMath.Examples.PolyTimeAgent

open Turing Turing.TM2.Stmt MarketMath.Core

/-- Pop the input stack until it is empty, then halt. The state records whether the last
pop found a symbol. -/
def drain : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := pop false (fun _ symbol => symbol.isSome) (branch (fun found => found) (goto fun _ => ()) halt)

/-- A running configuration with `rest` still on the input stack. -/
def running (found : Bool) (rest : List Bool) : drain.Cfg :=
  ⟨some (), found, fun (k : Bool) => if k = false then rest else ([] : List Bool)⟩

theorem step_cons (found x : Bool) (rest : List Bool) :
    drain.step (running found (x :: rest)) = some (running true rest) := by
  show some (TM2.stepAux _ _ _) = _
  simp only [drain, TM2.stepAux, running]
  simp only [↓reduceIte, List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem step_nil (found : Bool) :
    drain.step (running found []) = some (haltList drain []) := by
  show some (TM2.stepAux _ _ _) = _
  simp only [drain, TM2.stepAux, haltList]
  simp only [↓reduceIte, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
  congr 2
  funext k
  cases k
  · simp [Function.update]
  · rfl

theorem iterate_drain (found : Bool) :
    ∀ rest : List Bool,
      (flip bind drain.step)^[rest.length + 1] (some (running found rest)) = some (haltList drain [])
  | [] => by
      show drain.step (running found []) = _
      exact step_nil found
  | x :: rest => by
      rw [List.length_cons, Function.iterate_succ_apply]
      change (flip bind drain.step)^[rest.length + 1] (drain.step (running found (x :: rest))) = _
      rw [step_cons]
      exact iterate_drain true rest

theorem init_is_running (input : List Bool) : initList drain input = running false input := by
  simp only [initList, running, drain]
  congr 1

/-- `drain` halts with empty output in `n + 1` steps. -/
theorem drain_runs (input : List Bool) :
    (flip bind drain.step)^[input.length + 1] (some (initList drain input)) =
      some (haltList drain []) := by
  rw [init_is_running]
  exact iterate_drain false input

abbrev Ev := Event ℕ ℕ ℕ ℚ

/-- The agent that observes and never acts. -/
def silent : Population ℕ ℕ ℕ ℚ Unit Unit :=
  ⟨fun _ => 0, fun _ _ => (), fun _ _ => none, fun _ => False⟩

/-- One symbol per observation. -/
def encodeHistory (history : List Unit) : List Bool := history.map fun _ => false

/-- No action is the empty word. Any action is a single symbol. -/
def encodeAction : Option Ev → List Bool
  | none => []
  | some _ => [true]

/-- The silent agent is computed by `drain` within `X + 1` steps. -/
noncomputable def silentMachine :
    TM2ComputableInPolyTime encodeHistory encodeAction (silent.program ()) where
  tm := drain
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun history :=
    { steps := (encodeHistory history).length + 1
      evals_in_steps := by
        convert drain_runs (encodeHistory history) using 3 <;>
          first | rfl | exact congrArg _ (List.map_id _)
      steps_le_m := by simp }

/-- **A concrete polynomial-time agent.** -/
theorem silent_is_polyTime : silent.PolyTimeAgent encodeHistory encodeAction () :=
  ⟨silentMachine⟩

end MarketMath.Examples.PolyTimeAgent
