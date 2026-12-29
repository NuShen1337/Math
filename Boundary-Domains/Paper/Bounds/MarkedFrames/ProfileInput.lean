import Paper.Bounds.MarkedFrames.FixedProfile
import Paper.Bounds.Anchors.JointConversion

/-! # The actual bounded-aspect input for a prescribed rank profile -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

variable [Fintype V]

variable {χ : ℕ} {ζ Φ : ℝ}

/-- Use the coordinate vectors indexed by the columns as original data.
The same input works for all tested pairs and for every output dimension. -/
theorem profile_input (hr : 0 < ∑ v, r v) (c : Index r → Fin χ)
    (hz : 0 < ζ) (hΦ : ζ ≤ min 1 (Φ^2-1)/8) :
    ∃ (B : ℕ) (A : Chart (Index r) B) (b : ℝ)
      (Z : Points (Index r) B (B + Fintype.card (Index r))),
      0 < b ∧ b^2 = ζ/4 ∧ (1+ζ)/ζ ≤ (B:ℝ) ∧
      (B:ℝ) ≤ (32/(b^2/(1+ζ))^2)*χ*Real.log (2+Fintype.card (Index r)) ∧
      Marked A b Z ∧ AllDistances Φ Z ∧
      (∀ v w, v ≠ w → mark A b Z v w = 0) ∧
    (∀ m (Y : Points (Index r) B m), Marked A b Y →
      B < m ∧ ∃ P : Projections V (m-B), Represents A b Y P ∧
        (∀ v, IsProjection (P v) ∧ (P v).rank = r v) ∧
        (∑ v, ((P v).rank:ℝ))/((m-B:ℕ):ℝ) = (∑ v, (r v:ℝ))/((m-B:ℕ):ℝ) ∧
        (∀ v w, ‖P v*P w‖ = ‖mark A b Y v w‖/(2*b^2)) ∧
        ∀ edges : Finset (V × V),
          (∑ e ∈ edges, (P e.1 * P e.2).trace)/((m-B:ℕ):ℝ) =
            (∑ e ∈ edges, energy (mark A b Y e.1 e.2))/(4*b^4*((m-B:ℕ):ℝ))) ∧
    (∀ d (P : Projections V d), (∀ v, IsProjection (P v)) → (∀ v, (P v).rank = r v) →
      ∃ Y : Points (Index r) B (B+d), Marked A b Y ∧ Represents A b Y P) := by
  have hcard : 0 < Fintype.card (Index r) := by
    simpa [Index,Fintype.card_sigma] using hr
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
  have hχ : 0 < χ := (c i).pos
  let e := Fintype.equivFin (Index r)
  let g := fun v : Index r => EuclideanSpace.single (e v) (1 : ℝ)
  have hg (v) : ‖g v‖ = 1 := by simp [g]
  have ho : ∀ v w, v ≠ w → ⟪g v,g w⟫_ℝ = 0 := by
    intro v w h
    have hn : e v ≠ e w := fun he => h (e.injective he)
    simp [g,EuclideanSpace.inner_single_left,hn]
  obtain ⟨B,A,b,Z,hb,hb',hl,hu,hZ,hasp,he,-⟩ :=
    joint_conversion (E := Ne) (M := fun _ _ => 0) c hχ hz hΦ g hg ho
  refine ⟨B,A,b,Z,hb,hb',hl,hu,⟨hZ,?_⟩,hasp,?_,fixed_profile A hb hr⟩
  · intro v i j hn
    exact he ⟨v,i⟩ ⟨v,j⟩ (by simpa using hn) false false
  intro v w hn
  ext i j
  exact he ⟨v,i⟩ ⟨w,j⟩ (fun h => hn (congrArg Sigma.fst h)) false false

end BoundaryDomains.Bounds.Anchor
