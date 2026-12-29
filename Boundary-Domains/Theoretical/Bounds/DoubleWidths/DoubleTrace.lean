import Theoretical.Bounds.DoubleWidths.DoubleBlock
import Theoretical.Bounds.SpectralBounds.PositiveCut
import Theoretical.Foundations.Coefficients.ColumnSupport

/-! # Realification doubles the available cut rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix RealBlocks Reduction
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n : ℕ} {t a : ℝ} {H B L : Square n} {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem realified_positive (h : H.PosSemidef) : (realify H).PosSemidef := by
  let U := CFC.sqrt H
  have hu : Uᴴ * U = H := by
    rw [show Uᴴ = U from (CFC.sqrt_nonneg H).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self H h.nonneg
  rw [← hu,realify_mul,realify_star]
  exact posSemidef_conjTranspose_mul_self _

theorem realified_real (H : Square n) (i j : Fin (n+n)) : (realify H i j).im = 0 := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [split_real]
  cases i <;> cases j <;> simp [doubled,rePart,imPart]

theorem realified_rank (B : Square n) : (realify B).rank ≤ B.rank*2 := by
  obtain ⟨P,_,hp,_,_,he,_,hr⟩ := Factor.range_matrix
    (show ∀ i j, Coeff.complex.admits (B i j) from fun _ _ => by simp [Coeff.admits])
  have h := congrArg realify he
  rw [realify_mul] at h
  exact (congrArg Matrix.rank h.symm).trans_le ((rank_mul_le_left _ _).trans_eq
    ((realify_rank hp).trans (congrArg (· * 2) hr)))

theorem realified_above (h : H.PosSemidef) (ht : 0 ≤ t) :
    above (realified_positive h) t ≤ above h t * 2 := by
  obtain ⟨B,_,hb,hr⟩ := truncate h ht
  have he : ‖realify H - realify B‖ ≤ t := by
    rw [← map_sub]
    exact (contractive realify realify_mul realify_star _).trans hb
  exact (high_rank _ he).trans ((realified_rank B).trans_eq (congrArg (· * 2) hr))

end BoundaryDomains.Bounds.Spectral
