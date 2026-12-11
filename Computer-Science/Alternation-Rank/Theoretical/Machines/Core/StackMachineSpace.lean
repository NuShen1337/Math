import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle

open Turing StateTransition

variable {K Λ σ : Type} {Γ : K → Type}

/-- Maximum number of instructions executed along a path in one statement. -/
def statementDepth : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => statementDepth q + 1
  | .branch _ p q => max (statementDepth p) (statementDepth q) + 1
  | .goto _ | .halt => 1

def maxStatementDepth [Fintype Λ] (program : Λ → TM2.Stmt Γ Λ σ) : Nat :=
  Finset.univ.sup fun l => statementDepth (program l)

private theorem stepAux_stack_length [DecidableEq K] (q : TM2.Stmt Γ Λ σ) (r : σ)
    (tapes : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q r tapes).stk k).length ≤ (tapes k).length + statementDepth q := by
  induction q generalizing r tapes with
  | push j write q ih =>
    have bound : (Function.update tapes j (write r :: tapes j) k).length ≤ (tapes k).length + 1 := by
      by_cases h : k = j
      · subst j; simp
      · simp [Function.update_of_ne h]
    simp only [TM2.stepAux, statementDepth]
    exact (ih _ _).trans (by omega)
  | peek j read q ih =>
    simp only [TM2.stepAux, statementDepth]
    exact (ih _ _).trans (by omega)
  | pop j read q ih =>
    have bound : (Function.update tapes j (tapes j).tail k).length ≤ (tapes k).length := by
      by_cases h : k = j
      · subst j; simp [List.length_tail]
      · simp [Function.update_of_ne h]
    simp only [TM2.stepAux, statementDepth]
    exact (ih _ _).trans (by omega)
  | load f q ih =>
    simp only [TM2.stepAux, statementDepth]
    exact (ih _ _).trans (by omega)
  | branch f p q hp hq =>
    cases h : f r with
    | false =>
      simp only [TM2.stepAux, h, Bool.cond_false, statementDepth]
      exact (hq _ _).trans (by omega)
    | true =>
      simp only [TM2.stepAux, h, Bool.cond_true, statementDepth]
      exact (hp _ _).trans (by omega)
  | goto f => simp [statementDepth]
  | halt => simp [statementDepth]

private theorem step_stack_length [DecidableEq K] [Fintype Λ] (program : Λ → TM2.Stmt Γ Λ σ)
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step program a = some b) (k : K) :
    (b.stk k).length ≤ (a.stk k).length + maxStatementDepth program := by
  cases a with
  | mk l r t =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (program l) r t) = some b at h
      cases h
      have bound : statementDepth (program l) ≤ maxStatementDepth program := by
        unfold maxStatementDepth
        exact Finset.le_sup (f := fun state => statementDepth (program state)) (Finset.mem_univ l)
      exact (stepAux_stack_length (program l) r t k).trans (Nat.add_le_add_left bound _)

private theorem stack_length_iterate [DecidableEq K] [Fintype Λ] (program : Λ → TM2.Stmt Γ Λ σ)
    (n : Nat) {a b : TM2.Cfg Γ Λ σ} (h : (fun c : Option (TM2.Cfg Γ Λ σ) => c.bind (TM2.step program))^[n] (some a) = some b)
    (k : K) : (b.stk k).length ≤ (a.stk k).length + n * maxStatementDepth program := by
  induction n generalizing a with
  | zero =>
    change some a = some b at h
    cases h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (fun c : Option (TM2.Cfg Γ Λ σ) => c.bind (TM2.step program))^[n] (TM2.step program a) = some b at h
    cases hs : TM2.step program a with
    | none =>
      rw [hs, Function.iterate_fixed (f := fun c : Option (TM2.Cfg Γ Λ σ) => c.bind (TM2.step program)) rfl] at h
      cases h
    | some c =>
      rw [hs] at h
      have first := step_stack_length program hs k
      have rest := ih h
      rw [Nat.succ_mul]
      omega

/-- At every configuration reached within `time` steps, each stack has
length at most its initial length plus the per-step push budget times `time`. -/
theorem stack_length_in_time [DecidableEq K] [Fintype Λ] (program : Λ → TM2.Stmt Γ Λ σ)
    {a b : TM2.Cfg Γ Λ σ} {time : Nat} (h : EvalsToInTime (TM2.step program) a (some b) time) (k : K) :
    (b.stk k).length ≤ (a.stk k).length + time * maxStatementDepth program :=
  (stack_length_iterate program h.steps h.evals_in_steps k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end NPOracle
