import Theoretical.Bounds.Anchors.SpanSplit

/-! # Combining the label coordinates and a Gram witness in a Euclidean space -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

theorem pair_coordinates (B d : ℕ) :
    Nonempty (WithLp 2 (Space B × Space d) ≃ₗᵢ[ℝ] Space (B+d)) := by
  apply coordinates
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Space B × Space d)),
    Module.finrank_prod,plane_dimension,plane_dimension]

theorem direct_coordinates (B d : ℕ) :
    ∃ f : Space B → Space d → Space (B+d),
      ∀ x y u v, ‖f x u - f y v‖^2 = ‖x-y‖^2 + ‖u-v‖^2 := by
  obtain ⟨e⟩ := pair_coordinates B d
  refine ⟨fun x u => e (WithLp.toLp 2 (x,u)),fun x y u v => ?_⟩
  rw [← map_sub,e.norm_map,← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rfl

end BoundaryDomains.Bounds.Anchor
