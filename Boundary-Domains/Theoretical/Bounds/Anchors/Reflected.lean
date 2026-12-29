import Theoretical.Bounds.Anchors.Residual
import Theoretical.Bounds.Anchors.SignAxis

/-! # The two signs at a vertex give antipodal residuals in one common space -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

theorem residual_model (f : Space B →ₗᵢ[ℝ] Space m) (hb : 0 < b)
    (r : V → Bool → Space m) (hp : ∀ v i, r v i ∈ (LinearMap.range f.toLinearMap)ᗮ)
    (hn : ∀ v i, ‖r v i‖^2 = b^2) (ho : ∀ v, ‖r v false-r v true‖^2 = 4*b^2) :
    ∃ g : V → Space (m-B), (∀ v, ‖g v‖ = 1) ∧
      ∀ v w i j, ‖r v i-r w j‖^2 = 2*b^2*(1-sign i*sign j*⟪g v,g w⟫_ℝ) := by
  obtain ⟨_,⟨e⟩⟩ := remaining_coordinates f
  let u := fun v i => (⟨r v i,hp v i⟩ : ↥(LinearMap.range f.toLinearMap)ᗮ)
  let g := fun v => b⁻¹ • e (u v false)
  have hg (v) : ‖g v‖ = 1 := by
    have hu : ‖u v false‖ = b := (sq_eq_sq₀ (norm_nonneg _) hb.le).mp (hn v false)
    unfold g
    rw [norm_smul,e.norm_map,hu,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne']
  have hi (v i) : e (u v i) = (sign i*b) • g v := by
    have he : u v true = -u v false :=
      Subtype.ext (antipodal (hn v false) (hn v true) (ho v))
    cases i <;> simp [sign,g,he,smul_smul,hb.ne']
  refine ⟨g,hg,fun v w i j => ?_⟩
  have hh := signed_length b (hg v) (hg w) i j
  rw [← hi,← hi,← map_sub,e.norm_map] at hh
  exact hh

end BoundaryDomains.Bounds.Anchor
