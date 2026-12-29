import Theoretical.Foundations.Tables.Repair
import Mathlib.Analysis.Matrix.PosDef

/-! # Singular-value thresholding at a closed edge window -/

noncomputable section
namespace BoundaryDomains

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d : ℕ} {z : ℝ}

theorem squaredValues_sum (A : Square d) :
    ∑ i, squaredValues A i = (Aᴴ * A).trace.re := by
  rw [(isHermitian_conjTranspose_mul_self A).trace_eq_sum_eigenvalues]
  simp [squaredValues]

theorem badCount_trace (A : Square d) (z : ℝ) :
    (badCount A z : ℝ)*z^2 ≤ (Aᴴ * A).trace.re := by
  rw [← squaredValues_sum,badCount,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_of_lt ‹_›
  · exact eigenvalues_conjTranspose_mul_self_nonneg A i

theorem diagonalized (A : Square d) : ∃ U : unitary (Square d),
    (A * U.val)ᴴ * (A * U.val) = diagonal fun i => (squaredValues A i : ℂ) := by
  let h := isHermitian_conjTranspose_mul_self A
  refine ⟨h.eigenvectorUnitary,?_⟩
  have he := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [conjStarAlgAut_star_apply,star_eq_conjTranspose] at he
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc]
  exact he

theorem badCount_zero {A : Square d} (ha : ‖A‖ ≤ z) : badCount A z = 0 := by
  obtain ⟨U,hu⟩ := diagonalized A
  have h : ‖(A * U.val)ᴴ * (A * U.val)‖ ≤ z^2 := by
    rw [l2_opNorm_conjTranspose_mul_self,CStarRing.norm_mul_coe_unitary,← sq]
    exact pow_le_pow_left₀ (norm_nonneg A) ha _
  rw [hu,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (sq_nonneg _)] at h
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro i _
  have hg := h i
  rw [Complex.norm_real,Real.norm_eq_abs] at hg
  exact not_lt.mpr ((le_abs_self _).trans hg)

private theorem diagonal_cut (s : Fin d → ℝ) (z : ℝ) :
    ∃ D : Square d, IsProjection D ∧ D.rank = (Finset.univ.filter fun i => z^2 < s i).card ∧
      (1-D) * diagonal (fun i => (s i : ℂ)) * (1-D) =
        diagonal (fun i => if z^2 < s i then (0:ℂ) else (s i : ℂ)) := by
  let f := fun i => if z^2 < s i then (1:ℂ) else 0
  have hp : IsProjection (diagonal f) := by
    constructor
    · rw [diagonal_conjTranspose]
      congr 1
      funext i
      simp [f]
    · rw [diagonal_mul_diagonal]
      congr 1
      funext i
      simp [f]
  refine ⟨_,hp,?_,?_⟩
  · have ht := hp.trace_eq_rank
    rw [trace_diagonal] at ht
    simp only [f,← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one] at ht
    exact Nat.cast_injective (R := ℂ) ht.symm
  · rw [← diagonal_one,diagonal_sub,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [f]
    split <;> simp

theorem spectral_cut (A : Square d) (hz : 0 ≤ z) :
    ∃ B : Square d, ‖A-B‖ ≤ z ∧ B.rank ≤ badCount A z := by
  obtain ⟨U,hu⟩ := diagonalized A
  obtain ⟨D,hp,hr,he⟩ := diagonal_cut (squaredValues A) z
  refine ⟨A * U.val * D * (star U).val,?_,(rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans hr.le)⟩
  have hs : ‖A * U.val * (1-D)‖^2 ≤ z^2 := by
    rw [sq,← l2_opNorm_conjTranspose_mul_self,conjTranspose_mul,conjTranspose_sub,
      conjTranspose_one,hp.hermitian,← Matrix.mul_assoc,Matrix.mul_assoc _ (A * U.val)ᴴ,
      hu,he,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (sq_nonneg _)]
    intro i
    split
    · simpa using sq_nonneg z
    · have hn : 0 ≤ squaredValues A i := eigenvalues_conjTranspose_mul_self_nonneg _ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
      exact le_of_not_gt ‹_›
  rw [← CStarRing.norm_mul_coe_unitary _ U,Matrix.sub_mul,Matrix.mul_assoc _ (star U).val,
      coe_star, coe_star_mul_self, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one] at hs
  exact le_of_sq_le_sq hs hz

end BoundaryDomains
