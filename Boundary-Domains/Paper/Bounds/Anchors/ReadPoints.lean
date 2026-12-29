import Theoretical.Bounds.Anchors.Reflected

/-! # Recovering every signed distance from one unit vector per vertex -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

theorem read_points {A : Chart V B} {Y : Points V B m} (hb : 0 < b) (h : Anchored A b Y) :
    B ≤ m ∧ ∃ g : V → Space (m-B), (∀ v, ‖g v‖ = 1) ∧
      ∀ v w i j, ‖Y.data v i - Y.data w j‖^2 = target A b ⟪g v,g w⟫_ℝ v w i j := by
  obtain ⟨f,hf⟩ := anchor_isometry h
  let r (v : V) (i : Bool) := Y.data v i-Y.origin-f (A.label v i)
  have hh (v i) : f (A.label v i) + r v i = Y.data v i-Y.origin := by
    unfold r
    abel
  have hp (v i) : r v i ∈ (LinearMap.range f.toLinearMap)ᗮ := residual_perp h hf v i
  have he (v w i j) : ‖Y.data v i-Y.data w j‖^2 =
      ‖A.label v i-A.label w j‖^2 + ‖r v i-r w j‖^2 := by
    have hl := length_pair (A.label v i) (A.label w j) (hp v i) (hp w j)
    rwa [hh,hh,based_difference] at hl
  have ho (v) : ‖r v false-r v true‖^2 = 4*b^2 :=
    add_left_cancel ((he v v false true).symm.trans (h.opposite v))
  obtain ⟨g,hg,h₁⟩ := residual_model f hb r hp (residual_length h hf) ho
  refine ⟨(remaining_coordinates f).1,g,hg,fun v w i j => ?_⟩
  rw [he,h₁,target]

end BoundaryDomains.Bounds.Anchor
