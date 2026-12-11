import Theoretical.Rank.KrentelCircuitModel
import Theoretical.Rank.KrentelLayers
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.KrentelCircuit

open KrentelLayers UnboundedFormula

variable {k n : Nat}

theorem expected_eval (x : Transcript (width k n)) (i : Fin k) (t : Fin (width k n)) :
    (expected i t).eval x = opening i (read x i) t := by
  obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨p,b⟩,rfl⟩ := finProdFinEquiv.surjective u
  simp only [expected,opening,activeRow,Equiv.symm_apply_apply]
  by_cases h : a = i
  · subst a
    cases p using Fin.cases with
    | zero => by_cases e : b = 0 <;> simp [e]
    | succ j => by_cases e : b = 0 <;> simp [e,KrentelLayers.read]
  · simp [h]

theorem matches_iff (x : Transcript (width k n)) (i : Fin k) :
    (matchesRow i).eval x = true ↔ x = opening i (read x i) := by
  rw [matchesRow,eval_all,funext_iff]
  apply forall_congr'
  intro t
  rw [eval_agree,eval_input,expected_eval]
  cases x t <;> cases opening i (read x i) t <;> decide

theorem eval (V : Fin k → Formula k n) (P : Tests k n)
    (h : ∀ i x, (V i).eval x = P i (read x i)) (x : Transcript (width k n)) :
    (compile V).eval x = output P x := by
  apply Bool.eq_iff_iff.mpr
  simp only [compile,BooleanCircuit.eval_ofFormula,combine,eval_any,eval_both,
    Bool.and_eq_true,matches_iff,h,output,decide_eq_true_eq]

theorem rank (V : Fin k → Formula k n) (P : Tests k n)
    (h : ∀ i x, (V i).eval x = P i (read x i)) :
    IsRank (EmptyIndependent.empty _) (compile V).eval (topSystem _) (2 * (sat P).card) := by
  rw [funext (eval V P h)]
  exact KrentelLayers.rank P

end NPOracle.KrentelCircuit
