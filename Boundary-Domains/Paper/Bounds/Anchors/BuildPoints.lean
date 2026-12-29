import Theoretical.Bounds.Anchors.DirectFrame
import Theoretical.Bounds.Anchors.SignAxis

/-! # Constructing all anchor distances in exactly B plus d coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

theorem build_points (A : Chart V B) (b : ℝ) {g : V → Space d} (h : ∀ v, ‖g v‖ = 1) :
    ∃ Y : Points V B (B+d), Anchored A b Y ∧
      ∀ v w i j, ‖Y.data v i - Y.data w j‖^2 = target A b ⟪g v,g w⟫_ℝ v w i j := by
  obtain ⟨f,hf⟩ := direct_coordinates B d
  let Y : Points V B (B+d) :=
    ⟨f 0 0,fun j => f (A.axis j) 0,
      fun v i => f (A.label v i) ((sign i*b) • g v)⟩
  have he (v w i j) : ‖Y.data v i - Y.data w j‖^2 = target A b ⟪g v,g w⟫_ℝ v w i j := by
    simp only [Y,hf,signed_length b (h v) (h w),target]
  refine ⟨Y,⟨?_,?_,?_,?_,?_⟩,he⟩
  · intro i
    simp [Y,hf]
  · intro i j
    simp [Y,hf]
  · intro v i
    simp [Y,hf,scaled_norm b (h v)]
  · intro v i j
    simp [Y,hf,scaled_norm b (h v)]
  · intro v
    rw [he,target,real_inner_self_eq_norm_sq,h]
    norm_num [sign]
    ring

end BoundaryDomains.Bounds.Anchor
