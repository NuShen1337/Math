import Theoretical.Inverse.FieldList.TreeLift
import Theoretical.Inverse.FieldList.FieldWord
import Theoretical.Inverse.Shortening.ShortList

/-! # One equation with all auxiliary variables at the common repeated order -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Factor
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d k : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem join_repeat (X : Table V d) (Y : Table W d) (k : ℕ) :
    joined (fun i => amplify k (X i)) (fun i => amplify k (Y i)) =
      fun i => amplify k (joined X Y i) := by
  funext i
  cases i <;> rfl

theorem defects_repeat (T : List (Gate V)) (X : Table V d) (k : ℕ) :
    defects T 0 (fun i => amplify k (X i)) = defects T 0 X * k := by
  rw [defects_numerator,defects_numerator,Compiler.numerator_repeat]

theorem equation_lift [Fintype I] [IndexOrder I] (S : I → Term V) (hf : AverageOrder F k)
    (hd : 0 < d) (hx : Feasible F X) :
    ∃ T : Table (circuit S).Aux (d*k), Feasible F T ∧
      (circuit S).charge (fun i => amplify k (X i)) T 0 ≤ badCount (original S X) 0 * k := by
  obtain ⟨Y,hy,hv,he⟩ := chains_field S hx
  obtain ⟨U,hu,hw,hq⟩ := lift_tree (average S) hf hd (joined_feasible hx hy)
  refine ⟨joined (fun i => amplify k (Y i)) U,joined_feasible (hy.amplify k) hu,?_⟩
  change (finish (average S).network (aggregate (chains S))).charge _
    (joined (fun i => amplify k (Y i)) U) _ ≤ _
  rw [finish_charge,join_repeat,hq,defects_repeat,he 0 le_rfl,zero_mul,add_zero,add_zero,
    hw,average_value,hv,repeat_scalar_mul]
  have hh := scale_output S (amplify k (original S X)) (le_refl (0:ℝ))
  rw [mul_zero,badCount_at_zero (amplify k _),← repeat_eq k (original S X),repeat_rank] at hh
  rw [badCount_at_zero (original S X)]
  exact hh

end BoundaryDomains.Short
