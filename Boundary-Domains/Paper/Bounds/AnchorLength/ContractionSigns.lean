import Theoretical.Bounds.AnchorLength.RadialDirection
import Paper.Bounds.Anchors.BuildPoints

/-! # One-sided marked distances from radial Gram contractions -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ} {A : Chart V B}

theorem contraction_signs (A : Chart V B) (b : ℝ) {θ : V → V → ℝ}
    (u : V → Space n) (hu : ∀ v, ‖u v‖ = 1) (hm : ∀ v w, E v w → ⟪u v,u w⟫_ℝ = M v w)
    (g : V → Space d) (hg : ∀ v, ‖g v‖ = 1)
    (hc : ∀ v w, E v w → ⟪g v,g w⟫_ℝ = θ v w * M v w)
    (hθ : ∀ v w, E v w → θ v w ∈ Set.Icc (1-δ v w) 1) :
    ∃ Y : Points V B (B+d), Anchored A b Y ∧ ∀ v w, E v w →
      let i := (radialSigns M v w).1
      let j := (radialSigns M v w).2
      let x := target A b (M v w) v w i j
      change A b Y (M v w) v w i j ∈ Set.Icc 0 (2*b^2*δ v w) ∧
        (1 ≤ x → ‖Y.data v i-Y.data w j‖ ∈
          Set.Icc (Real.sqrt x) ((1+2*b^2*δ v w)*Real.sqrt x)) := by
  obtain ⟨Y,hy,he⟩ := build_points A b hg
  refine ⟨Y,hy,fun v w hw => ?_⟩
  have h₀ : |M v w| ≤ 1 := by
    rw [← hm v w hw]
    simpa [hu] using abs_real_inner_le_norm (u v) (u w)
  have hh := radial_band (A:=A) (b:=b) Y v w h₀ (hθ v w hw)
    (fun i j => by rw [he,hc v w hw])
  exact ⟨hh,fun hx => radial_length hx (norm_nonneg _) hh⟩

end BoundaryDomains.Bounds.Anchor
