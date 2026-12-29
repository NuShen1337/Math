import Paper.Inverse.GraphScore.SharpTable
import Theoretical.Inverse.GraphScore.SharpRanks
import Statement.Inverse.GraphScore.LightData
import Paper.Inverse.Tests.GraphColumns
import Theoretical.Inverse.Axes.Representatives

/-! # The threshold cost of the weighted graph from above -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable [Fintype J] (L : J → Row V) {Y : Table V m}

variable (B : ℕ)

theorem sharp_realize (hy : Feasible F Y) (hz : 0 ≤ z) :
    ∃ P : Table (Sharp L B) (11*m), Fits .complex (sharpGraph L B) z P ∧
      totalRank P + 11 * shortCount L Y z = quota L B * (11*m) := by
  let U : V → Forms.Frame m := fun v => ⟨Y v,(hy v).1⟩
  obtain ⟨P,X,hp,hf,h⟩ := graph_witness L U hz
  have ht := sharp_fits L P X hp (fun j => (h j).2.1)
    (fun j => (h j).2.2.1) (fun j => (h j).2.2.2.1) hz
  exact ⟨_,copy_fits ht (sharpName L B),
    sharp_count L B (P := P) (X := X) (fun j => badCount ((L j).value Y) z)
      (fun j => (h j).2.2.2.2) hf⟩

theorem sharp_bound (hy : Feasible F Y) (hm : 0 < m) (hz : 0 ≤ z) :
    (quota L B : ℝ) - optimum .complex (sharpGraph L B) (11*m) z ≤
      (shortCount L Y z : ℝ) / m := by
  obtain ⟨P,hp,hr⟩ := sharp_realize L B hy hz
  apply le_trans (sub_le_sub_left hp.le_optimum _)
  have he : (totalRank P : ℝ) + 11 * (shortCount L Y z : ℝ) = (quota L B : ℝ)*(11*m) := by
    exact_mod_cast hr
  rw [score,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

end BoundaryDomains.Compiler
