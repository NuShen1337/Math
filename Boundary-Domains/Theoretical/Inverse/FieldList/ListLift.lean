import Theoretical.Inverse.FieldList.FieldLift

/-! # Lifting a full list without paying the field multiplier twice -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Factor
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d k : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

variable [Fintype J]

theorem list_lift [IndexOrder J] (L : J → Expr V) (hf : AverageOrder F k)
    (hd : 0 < d) (hx : Feasible F X) :
    ∃ Z : Table (Wires L) (d*k), Feasible F Z ∧ numerator (shorten L) 0 Z ≤
      numerator L 0 X * k := by
  have hh (j : J) : ∃ T : Table (equations L j).Aux (d*k), Feasible F T ∧
      (equations L j).charge (fun i => amplify k (X i)) T 0 ≤ badCount (eval X (L j)) 0 * k := by
    simpa only [equations,oneEquation,terms_value] using equation_lift (terms (L j)) hf hd hx
  choose Y hy he using hh
  refine ⟨joined _ (together Y),joined_feasible (hx.amplify k) (together_feasible hy),?_⟩
  rw [short_total L _ _ le_rfl,numerator,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => he j

theorem lifted_price [IndexOrder J] (L : J → Expr V) (hf : AverageOrder F k) (hk : 0 < k)
    (hd : 0 < d) : price F (shorten L) (d*k) 0 ≤ price F L d 0 := by
  obtain ⟨X,hx,he⟩ := price_attained F L d 0
  obtain ⟨Z,hz,hs⟩ := list_lift L hf hd hx
  rw [← he]
  apply (price_le _ _ hz).trans
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans
  push_cast
  field_simp
  exact le_rfl

end BoundaryDomains.Short
