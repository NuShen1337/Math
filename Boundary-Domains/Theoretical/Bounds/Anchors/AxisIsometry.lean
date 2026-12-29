import Statement.Bounds.Anchors.AnchorData

/-! # The anchor distances determine the linear isometric embedding -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {A : Chart V B} {Y : Points V B m}

theorem based_difference (u v o : Space m) : (u-o)-(v-o) = u-v := by abel

theorem axis_inner (h : Anchored A b Y) (i j : Fin B) :
    ⟪Y.tip i-Y.origin,Y.tip j-Y.origin⟫_ℝ = ⟪A.axis i,A.axis j⟫_ℝ := by
  have he := h.pairs i j
  rw [← based_difference _ _ Y.origin,norm_sub_sq_real,h.radius,h.radius,norm_sub_sq_real] at he
  linarith

theorem basis_preserves_inner (a : Module.Basis (Fin B) ℝ (Space B))
    (f : Space B →ₗ[ℝ] Space m) (h : ∀ i j, ⟪f (a i),f (a j)⟫_ℝ = ⟪a i,a j⟫_ℝ)
    (x y : Space B) : ⟪f x,f y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have he (r t : Fin B → ℝ) :
      ⟪f (∑ i, r i • a i),f (∑ j, t j • a j)⟫_ℝ =
        ⟪∑ i, r i • a i,∑ j, t j • a j⟫_ℝ := by
    simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_right,
      real_inner_smul_left,h]
  simpa only [a.sum_repr] using he (a.repr x) (a.repr y)

theorem anchor_isometry (h : Anchored A b Y) :
    ∃ f : Space B →ₗᵢ[ℝ] Space m, ∀ i, f (A.axis i) = Y.tip i - Y.origin := by
  let f := A.axis.constr ℝ (fun i => Y.tip i-Y.origin)
  have he (i) : f (A.axis i) = Y.tip i-Y.origin := A.axis.constr_basis _ _ i
  have hf : ∀ i j, ⟪f (A.axis i),f (A.axis j)⟫_ℝ = ⟪A.axis i,A.axis j⟫_ℝ := by
    intro i j
    rw [he,he,axis_inner h]
  exact ⟨f.isometryOfInner (basis_preserves_inner _ _ hf),he⟩

end BoundaryDomains.Bounds.Anchor
