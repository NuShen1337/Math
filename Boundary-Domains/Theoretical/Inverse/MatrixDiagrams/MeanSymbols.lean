import Statement.Inverse.MatrixDiagrams.DiagramData
import Theoretical.Inverse.Obstruction.RingEval
import Theoretical.Inverse.Averages.MeanBuild

/-! # A bounded matrix is a natural multiple of a midpoint of two unitaries -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem scaled_midpoint {A : Square d} (hb : 0 < b) (ha : ‖A‖ ≤ b) :
    ∃ T : Table Bool d, Feasible .complex T ∧ (b:ℂ) • Short.half (T false) (T true) = A := by
  have hb' : (0:ℝ) < b := by positivity
  have h : ‖(b:ℂ)⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hb',mul_one]
    exact ha
  obtain ⟨T,ht,he⟩ := Short.realize_midpoint h
  exact ⟨T,ht,by rw [he,smul_inv_smul₀ (by positivity : (b:ℂ) ≠ 0)]⟩

theorem names_eval (b : R → ℕ) (T : Table (R × Bool) d) (r : R) :
    eval T (nameValue b r) = (b r:ℂ) • Short.half (T (r,false)) (T (r,true)) := by
  rw [nameValue,eval,eval,midpoint_eval,eval,eval,Rat.cast_natCast,Matrix.smul_mul,one_mul]

end BoundaryDomains.RankRing
