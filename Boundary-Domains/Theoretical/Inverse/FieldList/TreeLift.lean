import Theoretical.Inverse.FieldList.FieldAverage

/-! # One simultaneous lift of the entire averaging tree -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Factor
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d k : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem lift_tree (r : Tree V) (hf : AverageOrder F k) (hd : 0 < d) (hx : Feasible F X) :
    ∃ Y : Table r.network.Aux (d*k), Feasible F Y ∧
      r.network.read (fun v => amplify k (X v)) Y = amplify k (r.value X) ∧
      r.network.charge (fun v => amplify k (X v)) Y 0 = 0 := by
  induction r with
  | leaf p =>
    rw [← tree_repeat,Tree.network,Tree.value]
    exact ⟨fun _ => 1,feasible_identity _ _,pure_read _ _ _,pure_charge _ _ _ _⟩
  | node l r hl hr =>
    obtain ⟨Y,hy,hv,hu⟩ := hl
    obtain ⟨Z,hz,hw,hq⟩ := hr
    obtain ⟨A,ha,he⟩ := field_midpoint hf hd (tree_entries hx (Tree.node l r))
      (tree_bound hx _)
    rw [Tree.network]
    refine ⟨extend A Y Z,joined_feasible ha (joined_feasible hy hz),?_,?_⟩
    · rw [branch_read,he]
    · rw [branch_charge,hu,hq,hv,hw,he,Tree.value,repeat_scalar_mul,map_add]
      simp [localError,half,badCount_at_zero]

end BoundaryDomains.Short
