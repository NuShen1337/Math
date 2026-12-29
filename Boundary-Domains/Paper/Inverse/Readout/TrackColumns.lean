import Theoretical.Inverse.Readout.ReadBoth
import Paper.Inverse.Calibration.ReadTests
import Statement.Inverse.Repair.ChargesData

/-! # Recovering one assignment for all the light tests at once -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] {P : Table (Node L) (11*m)}

theorem track_rank (h : Fits F (finish L) 0 P) :
    ∃ U : V → Forms.Frame m,
      shortCount L (tuple U) 0 ≤ 2^58 * totalLoss L P := by
  obtain ⟨Y,hs,hy⟩ := read_tests (finish_control h) (by norm_num)
  have hr (j : J) := (hy _ j (row_charge .split P le_rfl j)
    (split_permitted _ le_rfl (by norm_num) _)).read_split h hs
  refine ⟨Y.var,?_⟩
  rw [shortCount,totalLoss,Finset.mul_sum]
  simp only [badCount_at_zero]
  exact Finset.sum_le_sum fun j _ => hr j

theorem track_mean (h : Fits F (finish L) z P) (hz : 0 ≤ z) (ht : z ≤ 1/40) :
    ∃ U : V → Forms.Frame m,
      (∑ j, Bounds.energy ((L j).value (tuple U))) ≤
        (2:ℝ)^116 * ((Fintype.card J:ℝ) * (((11*m:ℕ):ℝ)*z^2) + totalLoss L P) := by
  obtain ⟨Y,hs,hy⟩ := read_tests (finish_control h) (by linarith)
  have hr (j : J) := (hy _ j (row_charge .meanSquare P hz j)
    (mean_permitted _ hz _)).read_mean hz h hs
  refine ⟨Y.var,?_⟩
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hr j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.cast_sum] at he
  exact he

end BoundaryDomains.Compiler
