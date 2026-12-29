import Theoretical.Bounds.AnchorLength.LengthSquare
import Paper.Bounds.Anchors.ExactSubtraction

/-! # Enclosure of the feasible order sets before minimization -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ} {A : Chart V B}

theorem small_error (hb : 0 < b) (hε : ∀ v w, E v w → ε v w ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ v w, E v w → 1 ≤ target A b (M v w) v w (s v w).1 (s v w).2) :
    pointOrders A b E M (scale b (fun v w => ε v w/(2*b^2))) s ⊆
      lengthOrders A b E M ε s := by
  rintro m ⟨Y,hY,hy⟩
  refine ⟨Y,hY,fun v w he => square_to_length (hε v w he) (hx v w he) (norm_nonneg _) ?_⟩
  have h := hy v w he
  rw [change,scale,mul_div_cancel₀ _ (by positivity : 2*b^2 ≠ 0)] at h
  exact h

theorem large_error (hb : 0 < b) (hε : ∀ v w, E v w → ε v w ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ v w, E v w → target A b (M v w) v w (s v w).1 (s v w).2 ∈ Set.Icc (1:ℝ) (Φ^2)) :
    lengthOrders A b E M ε s ⊆
      pointOrders A b E M (scale b (fun v w => 3*Φ^2*ε v w/(2*b^2))) s := by
  rintro m ⟨Y,hY,hy⟩
  refine ⟨Y,hY,fun v w he => ?_⟩
  rw [change,scale,mul_div_cancel₀ _ (by positivity : 2*b^2 ≠ 0)]
  exact length_to_square (hε v w he) (hx v w he) (hy v w he)

end BoundaryDomains.Bounds.Anchor
