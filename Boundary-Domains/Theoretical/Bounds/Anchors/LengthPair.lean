import Theoretical.Bounds.Anchors.SpanSplit

/-! # Distances between a prescribed component and a perpendicular residual -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {f : Space B →ₗᵢ[ℝ] Space m}

theorem square_split (x : Space B) {u : Space m}
    (h : u ∈ (LinearMap.range f.toLinearMap)ᗮ) : ‖f x+u‖^2 = ‖x‖^2 + ‖u‖^2 := by
  have hz : ⟪f x,u⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp h _ ⟨x,rfl⟩
  rw [norm_add_sq_real,hz,mul_zero,add_zero,f.norm_map]

theorem length_pair (x y : Space B) {u v : Space m}
    (h : u ∈ (LinearMap.range f.toLinearMap)ᗮ)
    (k : v ∈ (LinearMap.range f.toLinearMap)ᗮ) :
    ‖(f x+u)-(f y+v)‖^2 = ‖x-y‖^2 + ‖u-v‖^2 := by
  rw [show (f x+u)-(f y+v) = f (x-y)+(u-v) by rw [map_sub]; abel]
  exact square_split _ ((LinearMap.range f.toLinearMap)ᗮ.sub_mem h k)

theorem antipodal {u v : Space m} (hu : ‖u‖^2 = b^2) (hv : ‖v‖^2 = b^2)
    (h : ‖u-v‖^2 = 4*b^2) : v = -u := by
  rw [norm_sub_sq_real] at h
  have he : ‖v+u‖^2 = 0 := by
    rw [norm_add_sq_real,real_inner_comm u v]
    linarith
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

end BoundaryDomains.Bounds.Anchor
