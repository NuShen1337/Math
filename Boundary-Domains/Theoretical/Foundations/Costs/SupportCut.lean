import Theoretical.Foundations.Corners.CornerRead
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # A support cutoff with operator-norm bounds on both sides -/

noncomputable section
namespace BoundaryDomains

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {t : ℝ} {A P E : Square d}

theorem IsProjection.positive (hp : IsProjection P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [hp.hermitian,hp.idem] at h

theorem diagonal_threshold (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : 0 < t) :
    let D := Matrix.diagonal (fun i => (s i : ℂ))
    ∃ E X : Square d, IsProjection E ∧ ‖(1-E)*D*(1-E)‖ ≤ t ∧ X*D = E ∧ ‖X‖ ≤ 1/t := by
  let f := fun i => if t ≤ s i then (1:ℂ) else 0
  let g := fun i => if t ≤ s i then (s i : ℂ)⁻¹ else 0
  refine ⟨diagonal f,diagonal g,⟨?_,?_⟩,?_,?_,?_⟩
  · rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp [f]
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp [f]
  · rw [← diagonal_one,diagonal_sub,diagonal_mul_diagonal,diagonal_mul_diagonal,
      l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg ht.le]
    intro i
    unfold f
    split
    · simpa using ht.le
    · simpa [Real.norm_eq_abs,abs_of_nonneg (hs i)] using (le_of_not_ge ‹_› : s i ≤ t)
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    unfold g f
    split
    · rename_i hi
      exact inv_mul_cancel₀ (by exact_mod_cast (ht.trans_le hi).ne')
    · exact zero_mul _
  · rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/t)]
    intro i
    unfold g
    split
    · rename_i hi
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs i),one_div]
      exact inv_anti₀ ht hi
    · rw [norm_zero]; positivity

theorem support_threshold (ha : A.PosSemidef) (ht : 0 < t) :
    ∃ E X : Square d, IsProjection E ∧ ‖(1-E)*A*(1-E)‖ ≤ t ∧ X*A = E ∧ ‖X‖ ≤ 1/t := by
  let s := ha.isHermitian.eigenvalues
  let D := diagonal (fun i => (s i : ℂ))
  let φ := conjStarAlgAut ℂ (Square d) ha.isHermitian.eigenvectorUnitary
  have hA : A = φ D := ha.isHermitian.spectral_theorem
  obtain ⟨E,X,he,hb,hx,hn⟩ := diagonal_threshold s ha.eigenvalues_nonneg ht
  refine ⟨φ E,φ X,⟨?_,?_⟩,?_,?_,?_⟩
  · change star (φ E) = φ E
    rw [← map_star]
    exact congrArg φ he.hermitian
  · rw [← map_mul,he.idem]
  · rw [hA,← map_one φ,← map_sub,← map_mul,← map_mul,StarAlgEquiv.norm_map]
    exact hb
  · rw [hA,← map_mul]
    exact congrArg φ hx
  · rwa [StarAlgEquiv.norm_map]

theorem small_complement (hp : IsProjection P) (he : IsProjection E)
    (ha : P ≤ A) (ht : 0 ≤ t) (hb : ‖(1-E)*A*(1-E)‖ ≤ t^2) :
    ‖(1-E)*P‖ ≤ t := by
  have hd := Residual.complement he
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (star_left_conjugate_le_conjugate ha (1-E))
    (star_left_conjugate_nonneg hp.positive.nonneg _)
  rw [star_eq_conjTranspose,hd.hermitian] at hn
  apply le_of_sq_le_sq _ ht
  rw [← l2_opNorm_conjTranspose, sq,← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_conjTranspose,conjTranspose_mul,hp.hermitian,hd.hermitian,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ P P,hp.idem]
  exact hn.trans hb

end BoundaryDomains
