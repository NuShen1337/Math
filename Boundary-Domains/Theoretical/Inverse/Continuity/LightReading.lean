import Statement.Inverse.GraphScore.LightData
import Statement.Bounds.Geometry.Definitions

/-! # Changing the normalization after recovery on the first graph -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem light_rank_scale {u b : ℕ} (hm : 0 < m) (hu : u ≤ 2^58*b) :
    (u:ℝ)/m / 2^200 ≤ (b:ℝ)/((11*m:ℕ):ℝ) := by
  have h : (u:ℝ) ≤ 2^58*b := by exact_mod_cast hu
  push_cast
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) b]

theorem light_mean_scale {u : ℝ} {b c : ℕ} (hm : 0 < m)
    (hu : u ≤ (2:ℝ)^116 * ((c:ℝ) * (((11*m:ℕ):ℝ)*z^2) + b)) :
    u / m ≤ (2:ℝ)^200 * ((c:ℝ)*z^2 + (b:ℝ)/((11*m:ℕ):ℝ)) := by
  push_cast at *
  calc
    _ ≤ (2:ℝ)^116 * ((c:ℝ) * (11*m*z^2) + b) / m := by gcongr
    _ = (2^116*11:ℝ) * ((c:ℝ)*z^2 + (b:ℝ)/(11*m)) := by field_simp
    _ ≤ _ := by gcongr;norm_num

end BoundaryDomains.Compiler
