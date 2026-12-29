import Statement.Inverse.SharedScore.GlobalData
import Theoretical.Inverse.SharedScore.Injections

/-! # A row uses a subset of the control cliques -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

theorem missing_le_global (P : Table (Node L) d) (j : J) :
    missing L P j ≤ globalLoss L P := by
  let f := markLost (setup L).layout P
  calc
    _ = ∑ b ∈ Finset.univ.image (markAt L j), f b :=
      (Finset.sum_image (mark_injective L j).injOn).symm
    _ ≤ ∑ b, f b := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := rfl

theorem total_le_global (P : Table (Node L) d) :
    totalLoss L P ≤ Fintype.card J * globalLoss L P := by
  apply (Finset.sum_le_sum fun j _ => missing_le_global P j).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

end BoundaryDomains.Compiler
