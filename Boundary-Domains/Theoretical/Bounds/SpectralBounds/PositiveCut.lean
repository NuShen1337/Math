import Statement.Bounds.Spectra.SpectralData
import Theoretical.Foundations.Costs.OptimalCut
import Theoretical.Foundations.Tables.Transport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Optimal spectral truncation within the positive cone -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem high_rank (h : H.PosSemidef) (he : ‖H-B‖ ≤ t) :
    above h t ≤ B.rank := by
  let s := h.isHermitian.eigenvalues
  let U := h.isHermitian.eigenvectorUnitary
  have ht := (norm_nonneg _).trans he
  have hh : H * U.val = U.val * Matrix.diagonal (fun i => (s i : ℂ)) := by
    calc
      H * U.val = (U.val * Matrix.diagonal (fun i => (s i : ℂ)) * star U.val) * U.val :=
        congrArg (· * U.val) h.isHermitian.spectral_theorem
      _ = _ := by rw [Matrix.mul_assoc _ (star U.val),coe_star_mul_self,Matrix.mul_one]
  have hs : (H * U.val)ᴴ * (H * U.val) = diagonal (fun i => ((s i ^ 2:ℝ) : ℂ)) := by
    rw [hh,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ U.valᴴ,
      ← star_eq_conjTranspose U.val,coe_star_mul_self,Matrix.mul_one,diagonal_conjTranspose,
      diagonal_mul_diagonal]
    congr 1
    funext i
    simp [sq]
  obtain ⟨L,hl,hp,hr⟩ := threshold_inverse _ _ hs ht
  have hc : ‖L * (H * U.val) - L * (B * U.val)‖ < 1 := by
    rw [← Matrix.mul_sub,← Matrix.sub_mul]
    refine (norm_mul_le _ _).trans_lt ?_
    rw [CStarRing.norm_mul_coe_unitary]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_lt hl
  have heq : above h t = (L*(H*U.val)).rank := by
    rw [hr,above]
    congr 1
    apply Finset.filter_congr
    intro i _
    exact (sq_lt_sq₀ ht (h.eigenvalues_nonneg i)).symm
  rw [heq]
  exact (hp.rank_of_close hc).trans
    ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))

theorem truncate (h : H.PosSemidef) (ht : 0 ≤ t) :
    ∃ B : Square n, B.PosSemidef ∧ ‖H-B‖ ≤ t ∧ B.rank = above h t := by
  let s := h.isHermitian.eigenvalues
  let f := fun i => if t < s i then (1:ℂ) else 0
  let D := diagonal (fun i => (s i : ℂ))
  let P := diagonal f
  let φ := conjStarAlgAut ℂ (Square n) h.isHermitian.eigenvectorUnitary
  have hh : H = φ D := h.isHermitian.spectral_theorem
  have hp : IsProjection P := by
    constructor
    · simp [P,diagonal_conjTranspose,f]
    · rw [show P = diagonal f by rfl,diagonal_mul_diagonal]
      congr 1
      funext i
      simp [f]
  have he : IsProjection (φ P) := by
    constructor
    · change star (φ P) = φ P
      rw [← map_star]
      exact congrArg φ hp.hermitian
    · rw [← map_mul,hp.idem]
  have hr : (φ P).rank = above h t := by
    have hu := he.trace_eq_rank
    rw [conjStarAlgAut_apply,trace_mul_comm,← Matrix.mul_assoc,coe_star_mul_self,
      Matrix.one_mul,trace_diagonal] at hu
    simp only [f,← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one] at hu
    exact Nat.cast_injective (R := ℂ) hu.symm
  have hc : ‖H-(φ P)ᴴ*H*φ P‖ ≤ t := by
    rw [he.hermitian,hh,← map_mul,← map_mul,← map_sub,StarAlgEquiv.norm_map]
    unfold D P
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_sub,
      l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg ht]
    intro i
    change ‖(s i:ℂ) - f i * (s i:ℂ) * f i‖ ≤ t
    by_cases hi : t < s i
    · simpa [f,hi] using ht
    · simpa [f,hi,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ s i from h.eigenvalues_nonneg i)]
        using (le_of_not_gt hi)
  exact ⟨_,h.conjTranspose_mul_mul_same _,hc,le_antisymm
    ((rank_mul_le_right _ _).trans_eq hr) (high_rank h hc)⟩

end BoundaryDomains.Bounds.Spectral
