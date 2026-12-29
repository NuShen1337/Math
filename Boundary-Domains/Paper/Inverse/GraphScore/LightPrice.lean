import Paper.Inverse.GraphScore.LightScore
import Paper.Inverse.GraphScore.LightTable
import Paper.Inverse.Tests.GraphColumns
import Theoretical.Inverse.Axes.Representatives

/-! # A table with the precise trajectory loss for every tuple -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable [Fintype J] (L : J → Row V) {Y : Table V m}

theorem light_realize (hy : Feasible F Y) (hz : 0 ≤ z) :
    ∃ P : Table (Light L) (11*m), Fits .complex (lightGraph L) z P ∧
      totalRank P + shortCount L Y z = amount L * (11*m) := by
  let U : V → Forms.Frame m := fun v => ⟨Y v,(hy v).1⟩
  obtain ⟨P,X,hp,hf,h⟩ := graph_witness L U hz
  have ht := cut_fits L P X hp (fun j => (h j).2.1)
    (fun j => (h j).2.2.1) (fun j => (h j).2.2.2.1) hz
  exact ⟨_,copy_fits ht (occurrence L),
    cut_rank L P X (fun j => badCount ((L j).value Y) z)
      (fun j => (h j).2.2.2.2.trans (h j).1.symm) hf⟩

theorem light_bound (hy : Feasible F Y) (hm : 0 < m) (hz : 0 ≤ z) :
    (amount L : ℝ) - optimum .complex (lightGraph L) (11*m) z ≤
      (shortCount L Y z : ℝ) / m / 11 := by
  obtain ⟨P,hp,hr⟩ := light_realize L hy hz
  apply le_trans (sub_le_sub_left hp.le_optimum _)
  have he : (totalRank P : ℝ) + (shortCount L Y z : ℝ) = (amount L : ℝ)*(11*m) := by
    exact_mod_cast hr
  rw [score,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

end BoundaryDomains.Compiler
