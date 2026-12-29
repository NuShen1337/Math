import Theoretical.Bounds.Labels.CenteredBasis
import Theoretical.Bounds.Anchors.SpanSplit

/-! # Isometric coordinates on the subspace of zero-sum labels -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ι : Type} [Fintype ι]

theorem plane_coordinates (hn : Fintype.card ι = B+1) :
    Nonempty (↥(plane ι) ≃ₗᵢ[ℝ] Space B) := by
  have he : ones ι ≠ 0 := by
    intro h
    have hh := ones_square ι
    rw [h,inner_zero_left,hn] at hh
    exact (show (0:ℝ) < ↑(B+1:ℕ) by positivity).ne hh
  let : Fact (finrank ℝ (Row ι) = B+1) := ⟨by rw [finrank_euclideanSpace,hn]⟩
  exact coordinates (Submodule.finrank_orthogonal_span_singleton he)

theorem simplex_coordinates (hn : Fintype.card ι = B+1) :
    ∃ f : Row ι → Space B, (∀ x ∈ plane ι, ∀ y ∈ plane ι, ⟪f x,f y⟫_ℝ = ⟪x,y⟫_ℝ) ∧
      ∀ g : ι → Row ι, (∀ i, g i ∈ plane ι) → (∑ i, g i) = 0 → ∑ i, f (g i) = 0 := by
  obtain ⟨e⟩ := plane_coordinates hn
  let f := fun x : Row ι => if h : x ∈ plane ι then e ⟨x,h⟩ else 0
  have hf (x) (hx : x ∈ plane ι) : f x = e ⟨x,hx⟩ := by simp [f,hx]
  refine ⟨f,fun x hx y hy => ?_,fun g hg he => ?_⟩
  · rw [hf x hx,hf y hy,e.inner_map_map]
    rfl
  let z := fun i => (⟨g i,hg i⟩ : plane ι)
  have hz : ∑ i, z i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact he
  simp_rw [fun i => hf (g i) (hg i)]
  change (∑ i, e (z i)) = 0
  rw [← map_sum,hz,map_zero]

end BoundaryDomains.Bounds.Anchor
