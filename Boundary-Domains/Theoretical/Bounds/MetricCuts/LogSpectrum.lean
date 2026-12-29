import Theoretical.Bounds.MetricCuts.DiagonalOrder
import Theoretical.Bounds.LayerIntegral.IntegralBound

/-! # Logarithmic heights and matrix volume -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

open Forms

theorem list_volume (h : H.PosDef) : ∑ i, logList h i = volume H := by
  have ht : volume H = logDet H := rfl
  rw [ht]
  exact (congrArg logDet (resolve_original h) |>.trans
    (resolve_logDet _ (fun i => h.eigenvalues_pos i))).symm

theorem list_nonneg (h : H.PosDef) (he : 1 ≤ H) (i : Fin d) : 0 ≤ logList h i := by
  have ha := he
  rw [resolve_original h,← resolve_one h.isHermitian.eigenvectorUnitary,resolved_le] at ha
  exact Real.log_nonneg (ha i)

theorem count_height (h : H.PosDef) (hw : 0 < w) :
    Level.count (logList h) w = height h w := by
  rw [Level.count_pos _ hw]
  unfold height above
  congr 2
  apply filter_congr
  intro i _
  exact (Real.lt_log_iff_exp_lt (h.eigenvalues_pos i))

theorem shifted_height (h : H.PosDef) (hw : 0 < w) (s : ℝ) :
    Level.count (fun i => logList h i - s) w = height h (w+s) := by
  rw [Level.count_pos _ hw]
  unfold height above
  congr 2
  apply filter_congr
  intro i _
  rw [lt_sub_iff_add_lt]
  exact (Real.lt_log_iff_exp_lt (h.eigenvalues_pos i))

end BoundaryDomains.Bounds.Flow
