import Statement.Bounds.Anchors.AnchorData

/-! # Counting the coordinates left perpendicular to the anchor span -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

theorem plane_dimension (m : ℕ) : finrank ℝ (Space m) = m :=
  finrank_euclideanSpace_fin

theorem coordinates {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] (h : finrank ℝ Z = d) : Nonempty (Z ≃ₗᵢ[ℝ] Space d) :=
  ⟨((stdOrthonormalBasis ℝ Z).reindex (finCongr h)).repr⟩

theorem count_remaining (f : Space B →ₗᵢ[ℝ] Space m) :
    B + finrank ℝ ↥(LinearMap.range f.toLinearMap)ᗮ = m := by
  have he := (LinearMap.range f.toLinearMap).finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj (f := f.toLinearMap) f.injective,
    plane_dimension,plane_dimension] at he
  exact he

theorem remaining_coordinates (f : Space B →ₗᵢ[ℝ] Space m) :
    B ≤ m ∧ Nonempty (↥(LinearMap.range f.toLinearMap)ᗮ ≃ₗᵢ[ℝ] Space (m-B)) := by
  have he := count_remaining f
  exact ⟨by omega, coordinates (by omega)⟩

end BoundaryDomains.Bounds.Anchor
