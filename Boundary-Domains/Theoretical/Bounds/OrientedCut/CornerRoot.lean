import Statement.Bounds.OrientedCut.IncomingData
import Theoretical.Bounds.SpectralBounds.PositiveCut
import Theoretical.Bounds.KernelCut.MatrixCut
import Theoretical.Foundations.Tables.Compactness
import Theoretical.Foundations.Corners.JoinTables
import Theoretical.Foundations.Tables.Endpoints

/-! # Norms of compressed positive contractions -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset Spectral
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {R : V → Finset V}
  {d Δ : ℕ} {H A B : Square d} {P D : Table V d} {z w : ℝ}

theorem projection_nonneg (hp : IsProjection A) : 0 ≤ A := by
  have h := (posSemidef_conjTranspose_mul_self A).nonneg
  rwa [hp.hermitian,hp.idem] at h

theorem projection_interval (hp : IsProjection A) : 0 ≤ A ∧ A ≤ 1 :=
  ⟨projection_nonneg hp,sub_nonneg.mp (projection_nonneg (Residual.complement hp))⟩

theorem corner_bound (ha : IsProjection A) (hb : 0 ≤ B) (hle : B ≤ H) :
    ‖A*B*A‖ ≤ ‖A*H*A‖ := by
  have h : Aᴴ*B*A ≤ Aᴴ*H*A := star_left_conjugate_le_conjugate hle A
  have hn : 0 ≤ Aᴴ*B*A := star_left_conjugate_nonneg hb A
  rw [ha.hermitian] at h hn
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg h hn

theorem root_square (hh : 0 ≤ H) (ha : IsProjection A) :
    ‖CFC.sqrt H * A‖^2 = ‖A*H*A‖ := by
  rw [sq,← l2_opNorm_conjTranspose_mul_self,conjTranspose_mul,ha.hermitian,
    (CFC.sqrt_nonneg H).posSemidef.isHermitian.eq,← Matrix.mul_assoc,Matrix.mul_assoc A,
    CFC.sqrt_mul_sqrt_self H hh]

theorem norm_root (hh : 0 ≤ H) (ha : IsProjection A) (ht : ‖A*H*A‖ ≤ z) :
    ‖CFC.sqrt H * A‖ ≤ Real.sqrt z := by
  exact Real.le_sqrt_of_sq_le (by rw [root_square hh ha]; exact ht)

theorem root_one (hh : 0 ≤ H) (hs : H ≤ 1) (ha : IsProjection A) :
    ‖CFC.sqrt H * A‖ ≤ 1 := by
  have h := corner_bound ha hh hs
  rw [Matrix.mul_one,ha.idem] at h
  simpa using norm_root hh ha (h.trans ha.norm_le_one)

theorem root_cross (hh : 0 ≤ H) (ha : IsProjection A) (hb : IsProjection B)
    (hs : H ≤ 1) (ht : ‖A*H*A‖ ≤ z) : ‖A*H*B‖ ≤ Real.sqrt z := by
  have h : A*H*B = (CFC.sqrt H * A)ᴴ * (CFC.sqrt H * B) := by
    rw [conjTranspose_mul,ha.hermitian,(CFC.sqrt_nonneg H).posSemidef.isHermitian.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc A (CFC.sqrt H),CFC.sqrt_mul_sqrt_self H hh]
  rw [h]
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) (root_one hh hs hb)).trans (norm_root hh ha ht)

end BoundaryDomains.Bounds.Oriented
