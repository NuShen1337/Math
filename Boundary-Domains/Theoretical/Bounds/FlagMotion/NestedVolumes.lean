import Statement.Bounds.FlagMotion.FlagData
import Theoretical.Bounds.Observation.MotionBounds
import Theoretical.Foundations.Coefficients.FieldSupport

/-! # Transported prefix ranges form a complete flag -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}

theorem prefix_ortho (hu : Zᴴ * Z = 1) (hn : n ≤ d) :
    (prefixFrame Z hn)ᴴ * prefixFrame Z hn = 1 := by
  ext i j
  change (Zᴴ * Z) (Fin.castLE hn i) (Fin.castLE hn j) = (1 : Square n) i j
  rw [hu,Matrix.one_apply,Matrix.one_apply]
  simp

theorem prefix_invertible (hu : Zᴴ * Z = 1) (h : M * N = 1) (hn : n ≤ d) :
    IsUnit (((N*prefixFrame Z hn)ᴴ*(N*prefixFrame Z hn)).det) := by
  exact isUnit_iff_ne_zero.mpr (gram_pos h (prefix_ortho hu hn)).det_pos.ne'

theorem prefix_project (hu : Zᴴ * Z = 1) (h : M * N = 1) (hn : n ≤ d) :
    IsProjection (prefixRange N Z hn) := by
  exact columnProjection_proj _ (prefix_invertible hu h hn)

theorem prefix_dimension (hu : Zᴴ * Z = 1) (h : M * N = 1) (hn : n ≤ d) :
    (prefixRange N Z hn).rank = n := by
  exact (columnProjection_rank _ (prefix_invertible hu h hn)).trans (Fintype.card_fin _)

theorem prefix_contains (hu : Zᴴ * Z = 1) (h : M * N = 1)
    (hm : m ≤ d) (hn : n ≤ d) (hmn : m ≤ n) :
    prefixRange N Z hn * prefixRange N Z hm = prefixRange N Z hm := by
  have hf : prefixRange N Z hn * (N * prefixFrame Z hm) = N * prefixFrame Z hm := by
    ext i j
    exact congrFun (congrFun (columnProjection_fix _
      (prefix_invertible hu h hn)) i) (Fin.castLE hmn j)
  unfold prefixRange columnProjection at hf ⊢
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hf]

end BoundaryDomains.Bounds.Flow
