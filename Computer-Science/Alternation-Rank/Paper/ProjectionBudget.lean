import Paper.ProjectionOutputModel

namespace NPOracle.ProjectionBucket

open Complexity.ApproximateCounting Complexity.ApproximateCounting.Relative Polynomial

theorem seed_budget (n p f : Nat) :
    let d := 8*p*n
    let q := (d+4)*(12*(d+2+f)+1)
    probes n p f = q ∧ seedWidth n p f ≤ q*((d+3)*(d+1)) := by
  intro d q
  refine ⟨rfl,?_⟩
  let b := (12*(d+2+f)+1)*((d+3)*(d+1))
  calc
    _ ≤ ∑ _ : Fin (d+4), b := by
      unfold seedWidth Weak.hashingSeedWidth
      apply Finset.sum_le_sum
      intro j _
      have le : j.val ≤ d+3 := Nat.le_of_lt_succ j.isLt
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (d+1) le)
    _ = q*((d+3)*(d+1)) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      exact (Nat.mul_assoc _ _ _).symm

noncomputable def randomBudget (n p f : Polynomial Nat) :=
  let d := C 8 * p * n
  (d+C 4)*(C 12*(d+C 2+f)+1)*((d+C 3)*(d+1))

theorem budget_bound (n p f : Polynomial Nat) (i : Nat) :
    seedWidth (n.eval i) (p.eval i) (f.eval i) ≤ (randomBudget n p f).eval i := by
  simp only [randomBudget,eval_mul,eval_add,eval_C,eval_one]
  exact (seed_budget _ _ _).2

end NPOracle.ProjectionBucket
