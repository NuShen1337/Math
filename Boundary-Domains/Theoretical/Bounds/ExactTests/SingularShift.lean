import Theoretical.Bounds.ExactTests.ExactGram

/-! # A singular positive semidefinite point on a Hermitian line -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}

theorem last_scale {y : Fin d → ℝ} (hy : ∃ i, y i ≠ 0) :
    ∃ c : ℝ, (∀ i, c * y i ≤ 1) ∧ ∃ i, c * y i = 1 := by
  obtain ⟨i,hi⟩ := hy
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|)
    ⟨i,Finset.mem_univ _⟩
  have hpos := (abs_pos.mpr hi).trans_le (hj i (Finset.mem_univ _))
  refine ⟨(y j)⁻¹,?_,j,inv_mul_cancel₀ (abs_pos.mp hpos)⟩
  intro k
  apply (le_abs_self _).trans
  rw [abs_mul,abs_inv]
  exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact hj _ (Finset.mem_univ _))

theorem singular_diagonal {y : Fin d → ℝ} (hy : ∃ i, y i ≠ 0) :
    ∃ c : ℝ, let D : Block K d d := 1 - c • diagonal (RCLike.ofReal ∘ y)
             D.PosSemidef ∧ D.rank < d := by
  classical
  obtain ⟨c,hu,i,hi⟩ := last_scale hy
  let z := fun j => ((1 - c * y j : ℝ) : K)
  have he : (1 : Block K d d) - c • diagonal (RCLike.ofReal ∘ y) = diagonal z := by
    ext j k
    simp [Matrix.one_apply,diagonal_apply,z,RCLike.real_smul_eq_coe_mul]
    split <;> simp
  refine ⟨c,?_⟩
  rw [he]
  constructor
  · exact posSemidef_diagonal_iff.mpr fun j => RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hu j))
  · rw [rank_diagonal]
    have hh := Fintype.card_subtype_lt (p := fun j => z j ≠ 0) (x := i)
      (by simp only [z,hi,sub_self,RCLike.ofReal_zero,ne_eq,not_true_eq_false,not_false_eq_true])
    rwa [Fintype.card_fin] at hh

theorem singular_shift (hh : H.IsHermitian) (hn : H ≠ 0) :
    ∃ c : ℝ, ((1 : Block K d d) - c • H).PosSemidef ∧ (1 - c • H).rank < d := by
  have hy : ∃ i, hh.eigenvalues i ≠ 0 := by
    by_contra! h
    apply hn
    have he := hh.spectral_theorem
    simpa [Function.comp_def,h] using he
  obtain ⟨c,hp,hr⟩ := singular_diagonal (K := K) hy
  let U := hh.eigenvectorUnitary
  let D : Block K d d := (1 : Block K d d) - c • diagonal (RCLike.ofReal ∘ hh.eigenvalues)
  have he : (1 : Block K d d) - c • H = U.val * D * U.valᴴ := by
    change _ = conjStarAlgAut K (Block K d d) U D
    have hs (X : Block K d d) :
        conjStarAlgAut K (Block K d d) U (c • X) = c • conjStarAlgAut K (Block K d d) U X := by
      rw [conjStarAlgAut_apply,conjStarAlgAut_apply,Matrix.mul_smul,Matrix.smul_mul]
    unfold D
    rw [map_sub,map_one,hs,← hh.spectral_theorem]
  refine ⟨c,?_⟩
  rw [he]
  exact ⟨hp.mul_mul_conjTranspose_same _,(rank_mul_le_left _ _).trans_lt
    ((rank_mul_le_right _ _).trans_lt hr)⟩

end BoundaryDomains.Bounds.Reduction
