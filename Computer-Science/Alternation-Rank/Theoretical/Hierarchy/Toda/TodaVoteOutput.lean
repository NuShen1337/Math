import Theoretical.Hierarchy.Toda.TodaVoteMachine

namespace NPOracle.TodaVote.Output

open Turing BitOracleTime TodaExistential.Timed.CountAccess

attribute [local instance] FinTM2.kDecidableEq

variable (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (O : List Bool → List Bool)
  (v : M.σ) (t : Work M)

theorem reverse (xs acc : List Bool) :
    Runs M input O (stage M .reverse v t xs acc false)
      (stage M .skip v t [] (xs.reverse ++ acc) false) (xs.length+1) [] := by
  induction xs generalizing acc with
  | nil =>
    refine run_one M input O _ _ _ _ _ _ rfl ?_
    simp only [control,go,TM2.stepAux,rawStack,bank]
    rfl
  | cons x xs ih =>
    have h : Runs M input O (stage M .reverse v t (x::xs) acc false)
        (stage M .reverse v t xs (x::acc) false) 1 [] := by
      refine run_one M input O _ _ _ _ _ _ rfl ?_
      simp only [control,go,TM2.stepAux,rawStack,revStack,bank]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.follow (ih (x::acc))).widen (by omega)

private def result (xs : List Bool) (prev : Bool) : Nat → Bool
  | 0 => xs.head?.getD false || prev
  | k+1 => xs[k+1]?.getD false || xs[k]?.getD false

private theorem tail_result (xs : List Bool) (prev : Bool) (k : Nat) :
    result xs.tail (xs.head?.getD false) k = result xs prev (k+1) := by
  cases k with
  | zero => simp only [result,List.head?_eq_getElem?,List.getElem?_tail]
  | succ i => simp only [result,List.getElem?_tail]

private theorem skip (xs : List Bool) (prev : Bool) (marks : List (M.Γ M.k₁)) :
    ∃ d : Cfg M, Runs M input O (stage M .skip v (Function.update t M.k₁ marks) [] xs prev)
      d (marks.length+1) [] ∧ d.l = none ∧ d.stk (.inr false) = [result xs prev marks.length] := by
  induction marks generalizing xs prev with
  | nil =>
    refine ⟨_,run_one M input O _ _ _ _ _ _ rfl rfl,?_,?_⟩
    · simp only [control,TM2.stepAux,bank,Function.update_self]
      rfl
    · simp only [control,TM2.stepAux]
      erw [work]
      simp only [bank,Function.update_self,rawStack]
      rfl
  | cons y ys ih =>
    have h : Runs M input O (stage M .skip v (Function.update t M.k₁ (y::ys)) [] xs prev)
        (stage M .skip v (Function.update t M.k₁ ys) [] xs.tail (xs.head?.getD false)) 1 [] := by
      refine run_one M input O _ _ _ _ _ _ rfl ?_
      simp only [control,go,TM2.stepAux]
      erw [work]
      simp only [bank,Function.update_self,Function.update_idem,revStack]
      rfl
    obtain ⟨d,r,halt,out⟩ := ih xs.tail (xs.head?.getD false)
    rw [tail_result xs prev] at out
    exact ⟨d,(h.follow r).widen (by simp; omega),halt,out⟩

theorem extract (xs : List Bool) :
    ∃ d : Cfg M, Runs M input O (stage M .reverse v t xs [] false)
      d (xs.length+1+((t M.k₁).length+1)) [] ∧ d.l = none ∧
      d.stk (.inr false) = [read (BitOracleCount.decode xs) (t M.k₁).length] := by
  have h := reverse M input O v t xs []
  rw [List.append_nil] at h
  obtain ⟨d,r,halt,out⟩ := skip M input O v t xs.reverse false (t M.k₁)
  rw [Function.update_eq_self] at r
  refine ⟨d,h.follow r,halt,out.trans ?_⟩
  cases (t M.k₁).length with
  | zero => simp only [result,read,CountDigit.decoded,List.head?_eq_getElem?,Bool.or_false]
  | succ n => simp [result,read,CountDigit.decoded]

end NPOracle.TodaVote.Output
