import Paper.IndependentCircuitModel
import Theoretical.Machines.Circuits.BooleanCircuit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Theoretical.Machines.Circuits.UnboundedFormula
import Mathlib.Algebra.BigOperators.Fin

namespace NPOracle.IndependentCircuit
open EmptyIndependent UnboundedFormula

variable {m n : Nat}

theorem check_eval (H : Graph m) (k : Nat) (x : Transcript m) (y : Transcript (m+k))
    (agree : ∀ i, y (i.castAdd k) = x i) :
    (check H k).eval y = independent H (support x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,eval_all,eval_neg,eval_both,eval_input,eval_literal,agree,
    independent,decide_eq_true_eq,support,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro i a ha b hb
    have h := i (finProdFinEquiv (a,b))
    simpa [ha,hb] using h
  · intro h t
    generalize finProdFinEquiv.symm t = p
    cases p with
    | mk a b =>
      cases ha : x a <;> cases hb : x b <;> simp
      exact h a ha b hb

private def weight (x : Transcript m) (k : Nat) (h : k ≤ m) :=
  ∑ i : Fin k, if x (i.castLE h) then 1 else 0

theorem build_eval (H : Graph m) (x : Transcript m) :
    (build H).eval x = (independent H (support x) && (support x).card % 2 == 1) := by
  let y := (build H).values x (m+2) le_rfl
  have input (i : Fin m) : y (i.castAdd (m+2)) = x i := ((build H).values_run x).1 i
  have step (i : Fin (m+2)) :
      y (i.natAdd m) = (gate H i).eval (fun j => y ⟨j.val, by omega⟩) :=
    ((build H).values_run x).2 i
  have parity (k : Nat) (h : k ≤ m) :
      y (Fin.natAdd m (⟨k,by omega⟩ : Fin (m+2))) = (weight x k h % 2 == 1) := by
    induction k with
    | zero => rw [step]; simp [gate,weight]
    | succ k ih =>
      have hk := Nat.le_of_succ_le h
      have hw : weight x (k+1) h = weight x k hk + (if x ⟨k,h⟩ then 1 else 0) := by
        unfold weight
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [step,gate,dite_eq_right (show k+1 ≠ m+1 by omega),dite_eq_right (Nat.succ_ne_zero k),
        eval_xor,eval_input,eval_input,hw]
      change Bool.xor (y (Fin.natAdd m (⟨k,by omega⟩ : Fin (m+2))))
        (y ((⟨k,h⟩ : Fin m).castAdd (m+2))) = _
      rw [input,ih hk]
      cases hx : x ⟨k,h⟩
      · simp
      · apply Bool.eq_iff_iff.mpr
        simp
        omega
  have hw : weight x m le_rfl = (support x).card := by
    simp [weight,support]
  change y ((Fin.last (m+1)).natAdd m) = _
  rw [step,gate,dite_eq_left (show (Fin.last (m+1)).val = m+1 from rfl),eval_both,eval_input,check_eval H (Fin.last (m+1)).val x (fun j => y ⟨j.val,by omega⟩) (fun i => input i)]
  exact congrArg (fun b => independent H (support x) && b)
    (by rw [← hw]; exact parity m le_rfl)

theorem compile_eval (H : Graph n) (x : Transcript (n*2)) :
    (compile H).eval x = output H x := build_eval _ _

theorem gate_count (H : Graph n) : (compile H).gateCount = n*2+2 := rfl

theorem nodes (H : Graph m) :
    (build H).formulaNodes ≤ 9 * (m+1) + (3 + m*m*6) := by
  change ((List.finRange (m+2)).map fun i => (gate H i).size).sum ≤ _
  rw [← List.ofFn_eq_map,List.sum_ofFn,Fin.sum_univ_castSucc]
  apply Nat.add_le_add
  · have le : ∀ i : Fin (m+1), (gate H i.castSucc).size ≤ 9 := by
      intro i
      rw [gate,dite_eq_right (show i.castSucc.val ≠ m+1 by simp; omega)]
      split <;> simp [UnboundedFormula.xor]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  · have hcheck : (check H (m+1)).size ≤ 1 + m*m*6 := by
      apply size_all_le
      intro i
      simp
    rw [gate,dite_eq_left (show (Fin.last (m+1)).val = m+1 from rfl),size_both,size_input,
      Fin.val_last]
    omega

theorem compile_nodes (H : Graph n) :
    (compile H).formulaNodes ≤ 9 * (n*2+1) + (3 + (n*2)*(n*2)*6) := nodes _

end NPOracle.IndependentCircuit
