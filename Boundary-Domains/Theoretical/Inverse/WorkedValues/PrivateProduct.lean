import Theoretical.Inverse.WorkedValues.VanishingNorm

/-! # Two erroneous equality tests can be hidden by one shared multiplication -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

theorem repeated_product {n : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ∃ (A : ℕ → Square d) (Z : Square d),
      A 0 = 1 ∧ (∀ i, A i ∈ unitary (Square d)) ∧ Z ∈ unitary (Square d) ∧
      A n = Z ∧
      (∑ i ∈ Finset.range n, badCount (A (i+1)-1*A i) 0) +
        2*badCount (Z-A n) 0 < 2*badCount (Z-(1:Square d)^n) 0 := by
  let Z := -(1:Square d)
  let A := fun i : ℕ => if i=0 then (1:Square d) else Z
  have hu : Z ∈ unitary (Square d) := by
    constructor <;> simp [Z]
  have hr : badCount (Z-1) 0 = d := by
    have he : Z-1=(-2:ℂ) • (1:Square d) := by simp [Z,two_smul,sub_eq_add_neg]
    rw [badCount_at_zero,he,rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (-2:ℂ)≠0)),rank_one,Fintype.card_fin]
  have he : A n=Z := by simp [A,hn.ne']
  have hx : (∑ i ∈ Finset.range n, badCount (A (i+1)-1*A i) 0) = d := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · simpa [A] using hr
    intro i _ hi
    simp [A,hi,badCount_at_zero]
  refine ⟨A,Z,rfl,fun i => ?_,hu,he,?_⟩
  · unfold A
    split
    · exact one_mem _
    · exact hu
  rw [hx,he,sub_self,badCount_at_zero,rank_zero,one_pow,hr]
  omega

end BoundaryDomains.Short
