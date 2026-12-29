import Theoretical.Foundations.TapeComposition.InstructionGrowth
import Theoretical.Foundations.TapeComposition.InterfaceWord

/-! # The intermediate word length and the time polynomial for a composite run -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

open Polynomial

theorem stack_growth (M : FinTM2) (c d : M.Cfg) (m : ℕ)
    (h : (flip bind M.step)^[m] (some c) = some d) (j : M.K) :
    (d.stk j).length ≤ (c.stk j).length + m * pushBound M := by
  induction m generalizing c with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    cases h
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[m] (M.step c) = some d at h
    cases he : M.step c with
    | none =>
      have hh : flip bind M.step none = none := rfl
      rw [he,Function.iterate_fixed hh] at h
      contradiction
    | some t =>
      rw [he] at h
      have ht := one_transition M c t he j
      have hr := ih t h
      rw [Nat.succ_mul]
      omega

theorem final_length (M : FinTM2) (x : List (M.Γ M.k₀)) (y : List (M.Γ M.k₁)) (m : ℕ)
    (h : (flip bind M.step)^[m] (some (initList M x)) = some (haltList M y)) :
    y.length ≤ x.length + m * pushBound M := by
  have hg := stack_growth M _ _ m h M.k₁
  rw [initial_word,final_word] at hg
  dsimp only at hg
  rw [Function.update_self] at hg
  by_cases e : M.k₁ = M.k₀
  · have he : (Function.update (fun i => ([] : List (M.Γ i))) M.k₀ x M.k₁).length = x.length := by
      rw [e,Function.update_self]
    rwa [he] at hg
  · rw [Function.update_of_ne e,List.length_nil] at hg
    omega

variable {A B D I J O : Type} {u : A → List I} {v : B → List J} {w : D → List O}
  {f : A → B} {g : B → D}

theorem output_length (U : TM2ComputableInPolyTime u v f) (a : A) :
    (v (f a)).length ≤ (lengthBudget U.tm U.time).eval (u a).length := by
  obtain ⟨⟨m,hm⟩,ht⟩ := U.outputsFun a
  have hg := final_length U.tm ((u a).map U.inputAlphabet.symm)
    ((v (f a)).map U.outputAlphabet.symm) m hm
  rw [List.length_map,List.length_map] at hg
  rw [lengthBudget,eval_add,eval_X,eval_mul,eval_C]
  exact hg.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)

theorem monotone_cost (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add,eval_add]; exact Nat.add_le_add hp hq
  | monomial n a =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

theorem joint_time (U : TM2ComputableInPolyTime u v f)
    (V : TM2ComputableInPolyTime v w g) (a : A) :
    U.time.eval (u a).length + V.time.eval (v (f a)).length ≤
      (jointBudget U.tm U.time V.time).eval (u a).length := by
  rw [jointBudget,eval_add,eval_comp]
  exact Nat.add_le_add_left (monotone_cost V.time (output_length U a)) _

end BoundaryDomains.FiniteTape
