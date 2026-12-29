import Theoretical.Inverse.Averages.MeanWire

/-! # Realizing the average tree at its input order -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem realize_midpoint {A : Square d} (ha : ‖A‖ ≤ 1) :
    ∃ T : Table Bool d, Feasible .complex T ∧ half (T false) (T true) = A := by
  obtain ⟨U,W,h⟩ := two_phases ha
  refine ⟨fun b => if b then W.val else U.val,?_,?_⟩
  · intro b
    refine ⟨?_,fun _ _ => trivial⟩
    cases b
    · exact U.property
    · exact W.property
  · change (2:ℂ)⁻¹ • (U.val + W.val) = A
    rw [h,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem tree_exact (r : Tree V) (hx : Feasible .complex X) :
    ∃ Y : Table r.network.Aux d, Feasible .complex Y ∧ r.network.read X Y = r.value X ∧
      ∀ s : ℝ, 0 ≤ s → r.network.charge X Y s = 0 := by
  induction r with
  | leaf p =>
    rw [Tree.network,Tree.value]
    exact ⟨fun _ => 1,feasible_identity _ _,pure_read _ _ _,fun _ _ => pure_charge _ _ _ _⟩
  | node l r hl hr =>
    obtain ⟨Y,hy,hv,hu⟩ := hl
    obtain ⟨Z,hz,hw,hq⟩ := hr
    obtain ⟨A,ha,he⟩ := realize_midpoint (tree_bound hx (Tree.node l r))
    rw [Tree.network]
    refine ⟨extend A Y Z,joined_feasible ha (joined_feasible hy hz),?_,?_⟩
    · rw [branch_read,he]
    · intro s hs
      rw [branch_charge,hu s hs,hq s hs,hv,hw,he,Tree.value]
      have hh : localError (half (l.value X) (r.value X)) (l.value X) (r.value X) = 0 := by
        rw [localError,sub_self,smul_zero]
      change badCount (localError (half (l.value X) (r.value X)) (l.value X) (r.value X)) s +
        (0+0) = 0
      rw [hh,badCount_zero (by simpa using hs)]

end BoundaryDomains.Short
