import Statement.Bounds.Anchors.CodeData

/-! # Scale and reserve estimates at the chosen aspect tolerance -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ζ Φ : ℝ}

theorem reserve_size (hz : 0 < ζ) (hb : b^2 = ζ/4) (hu : u = b^2/(1+ζ)) :
    0 < u ∧ u ≤ 1 ∧ (1+ζ)*u = b^2 ∧ (1+ζ)/ζ ≤ 1/u := by
  have hs : 0 < 1+ζ := by positivity
  have hp : 0 < b^2 := by rw [hb];positivity
  have he : (1+ζ)*u = b^2 := by rw [hu,mul_div_cancel₀ _ hs.ne']
  have h : 0 < u := hu.symm ▸ div_pos hp hs
  refine ⟨h,?_,he,?_⟩
  · rw [hu,div_le_iff₀ hs]
    linarith
  rw [div_le_div_iff₀ hz h]
  linarith

theorem simplex_size (hB : 0 < B) (hz : 0 < ζ) (h : (1+ζ)/ζ ≤ (B:ℝ)) :
    1 ≤ (1+ζ)*(1+1/(B:ℝ)) ∧ (1+ζ)*(1+1/(B:ℝ)) ≤ 1+3*ζ := by
  have hh : (1+ζ)/(B:ℝ) ≤ ζ := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hz).mp h
  rw [mul_add,mul_one,← mul_div_assoc,mul_one]
  constructor <;> linarith [show 0 ≤ (1+ζ)/(B:ℝ) by positivity]

theorem aspect_bound (hz : 0 < ζ) (h : ζ ≤ min 1 (Φ^2-1)/8) : 1+3*ζ ≤ Φ^2 := by
  linarith [min_le_right (1:ℝ) (Φ^2-1)]

end BoundaryDomains.Bounds.Anchor
