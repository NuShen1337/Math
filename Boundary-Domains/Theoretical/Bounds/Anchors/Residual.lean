import Theoretical.Bounds.Anchors.AxisIsometry
import Theoretical.Bounds.Anchors.LengthPair

/-! # All anchor-to-point tests determine the component in the anchor span -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {A : Chart V B} {Y : Points V B m} {f : Space B →ₗᵢ[ℝ] Space m}

theorem anchor_inner (h : Anchored A b Y) (v : V) (i : Bool) (j : Fin B) :
    ⟪Y.tip j-Y.origin,Y.data v i-Y.origin⟫_ℝ = ⟪A.axis j,A.label v i⟫_ℝ := by
  have he := h.others v i j
  rw [← based_difference _ _ Y.origin,norm_sub_sq_real,h.first,h.radius,norm_sub_sq_real] at he
  rw [real_inner_comm,real_inner_comm (A.label v i) (A.axis j)]
  linarith

theorem residual_perp (h : Anchored A b Y) (hf : ∀ i, f (A.axis i) = Y.tip i-Y.origin)
    (v : V) (i : Bool) :
    (Y.data v i-Y.origin)-f (A.label v i) ∈ (LinearMap.range f.toLinearMap)ᗮ := by
  let u := Y.data v i-Y.origin-f (A.label v i)
  have he (j) : ⟪f (A.axis j),u⟫_ℝ = 0 := by
    unfold u
    rw [inner_sub_right,f.inner_map_map,hf,anchor_inner h,sub_self]
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x,rfl⟩
  change ⟪f x,u⟫_ℝ = 0
  rw [← A.axis.sum_repr x]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,he,mul_zero,sum_const_zero]

theorem residual_length (h : Anchored A b Y) (hf : ∀ i, f (A.axis i) = Y.tip i-Y.origin)
    (v : V) (i : Bool) :
    ‖(Y.data v i-Y.origin)-f (A.label v i)‖^2 = b^2 := by
  have he := square_split (A.label v i) (residual_perp h hf v i)
  rw [show f (A.label v i)+(Y.data v i-Y.origin-f (A.label v i)) =
    Y.data v i-Y.origin by abel,h.first] at he
  exact (add_left_cancel he).symm

end BoundaryDomains.Bounds.Anchor
