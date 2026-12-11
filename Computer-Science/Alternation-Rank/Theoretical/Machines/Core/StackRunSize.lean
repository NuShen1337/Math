import Theoretical.Machines.Core.StackRunSizeModel

namespace NPOracle.StackRunSize

open Turing StateTransition

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]


theorem aux_length (q : TM2.Stmt Γ Λ σ) (r : σ) (t : (k : K) → List (Γ k)) (k : K) :
    ((TM2.stepAux q r t).stk k).length ≤ (t k).length + pushBound q := by
  induction q generalizing r t with
  | push j f q ih =>
    simp only [TM2.stepAux, pushBound]
    have step := ih r (Function.update t j (f r :: t j))
    have h : (Function.update t j (f r :: t j) k).length ≤ (t k).length + 1 := by
      by_cases e : k = j
      · subst k
        simp
      · simp [Function.update_of_ne e]
    omega
  | pop j f q ih =>
    simp only [TM2.stepAux, pushBound]
    have step := ih (f r (t j).head?) (Function.update t j (t j).tail)
    have h : (Function.update t j (t j).tail k).length ≤ (t k).length := by
      by_cases e : k = j
      · subst k
        simp
      · simp [Function.update_of_ne e]
    omega
  | peek j f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f y n hy hn =>
    cases hb : f r
    · simp only [TM2.stepAux, pushBound, hb]
      exact (hn _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [TM2.stepAux, pushBound, hb]
      exact (hy _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => exact le_rfl
  | halt => exact le_rfl

private theorem step_length (program : Λ → TM2.Stmt Γ Λ σ) (bound : Nat)
    (h : ∀ l, pushBound (program l) ≤ bound) {a b : TM2.Cfg Γ Λ σ}
    (run : TM2.step program a = some b) (k : K) : (b.stk k).length ≤ (a.stk k).length + bound := by
  obtain ⟨l,r,t⟩ := a
  cases l with
  | none => cases run
  | some l =>
    change some (TM2.stepAux (program l) r t) = some b at run
    obtain rfl := Option.some.inj run
    exact (aux_length _ _ _ _).trans (Nat.add_le_add_left (h l) _)

private theorem iterate_length (program : Λ → TM2.Stmt Γ Λ σ) (bound : Nat)
    (h : ∀ l, pushBound (program l) ≤ bound) (n : Nat) {a b : TM2.Cfg Γ Λ σ}
    (run : (flip bind (TM2.step program))^[n] (some a) = some b) (k : K) :
    (b.stk k).length ≤ (a.stk k).length + n * bound := by
  induction n generalizing a with
  | zero =>
    have e : a = b := Option.some.inj run
    simp [e]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run
    change (flip bind (TM2.step program))^[n] (TM2.step program a) = some b at run
    cases eq : TM2.step program a with
    | none =>
      have empty : (flip bind (TM2.step program))^[n] (none : Option (TM2.Cfg Γ Λ σ)) = none :=
        Function.iterate_fixed (f := flip bind (TM2.step program)) (x := none) rfl n
      rw [eq, empty] at run
      cases run
    | some a' =>
      rw [eq] at run
      have e := step_length program bound h eq k
      have rest := ih run
      rw [Nat.add_mul, Nat.one_mul]
      omega


/-- A halting or intermediate configuration has at most a machine constant
times the number of steps more cells on any given tape. -/
theorem length_after_run (M : FinTM2) {a b : M.Cfg} {n : Nat}
    (run : Nonempty (EvalsToInTime M.step a (some b) n)) (k : M.K) :
    (b.stk k).length ≤ (a.stk k).length + n * machineBound M := by
  let _ := M.ΛFin
  let _ := M.kDecidableEq
  obtain ⟨r⟩ := run
  have h (l : M.Λ) : pushBound (M.m l) ≤ machineBound M := by
    unfold machineBound
    exact Finset.le_sup (f := fun j => pushBound (M.m j)) (Finset.mem_univ l)
  have length := iterate_length M.m (machineBound M) h r.steps r.evals_in_steps k
  exact length.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ r.steps_le_m) _)

end NPOracle.StackRunSize
