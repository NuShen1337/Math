import Theoretical.Inverse.GraphScore.Reduced

/-! # Accounting for the unique changed slot of the private base -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable (L : J → Row V) (P : Table (Node L) d) (X : Table J d)

theorem cut_base (j : J) (a : ℕ) (h : (X j).rank + a = (P (Wnode L j)).rank) :
    totalRank (cutW L P X ∘ rail (some (Wsite L j))) + a =
      totalRank (P ∘ rail (some (Wsite L j))) := by
  let r := rail (R := Hold (Core L) (Trial L)) (some (Wsite L j))
  have he (i : Axis) : (cutW L P X (r i)).rank + (if i = 0 then a else 0) = (P (r i)).rank := by
    split
    · subst i
      change (cutW L P X (Wnode L j)).rank + a = _
      rw [cut_w]
      exact h
    · rename_i hi
      rw [show cutW L P X (r i) = P (r i) from cut_other L P X _ _ hi,add_zero]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at hs
  exact hs

end BoundaryDomains.Compiler
