import Theoretical.Inverse.GraphMinimum.CountSame
import Paper.Inverse.Programs.ReturnList

/-! # Each of the two return lists is bounded by the joint price -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem both_bills [Fintype I] (E F : I → I → Prop) (hd : 0 < d)
    (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    (Fintype.card I:ℝ) - price .complex (paired E F) d z ≤ optimum .complex E d z ∧
    (Fintype.card I:ℝ) - price .complex (paired E F) d z ≤ optimum .complex F d z := by
  obtain ⟨T,ht,he⟩ := price_attained .complex (paired E F) d z
  have hd' : Feasible .complex (direct T) := fun i => ht (i,false)
  have hl := price_le (returnList E) z hd'
  have hr := price_le (returnList F) z (reflected_feasible ht)
  rw [return_price E hd hz hu,return_numerator] at hl
  rw [return_price F hd hz hu,return_numerator] at hr
  rw [paired_cost E F T hz] at he
  change _ ≤ ((rent (direct T) z + edgeFees E (direct T) z:ℕ):ℝ)/d at hl
  change _ ≤ ((rent (reflected T) z + edgeFees F (reflected T) z:ℕ):ℝ)/d at hr
  rw [rent_equal ht hz] at hr
  rw [← he]
  constructor
  · rw [sub_le_comm]
    exact hl.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
  · rw [sub_le_comm]
    exact hr.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))

end BoundaryDomains.Minimum
