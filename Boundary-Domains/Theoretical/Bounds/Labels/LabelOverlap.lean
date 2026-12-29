import Theoretical.Bounds.Labels.PairedNorm
import Theoretical.Bounds.Signs.SignCode

/-! # Label separation within and across the color classes -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem tag_zero (p q : Fin χ × Bool) (x y : Word L) (h : p ≠ q) :
    ⟪tag p x,tag q y⟫_ℝ = 0 := by simp [tag_prod,h]

theorem tag_small {x y : Word L} (p : Fin χ × Bool) (hL : 0 < L)
    (h : |correlation x y| < (L:ℝ)*u) : |⟪tag p x,tag p y⟫_ℝ| < u := by
  rw [tag_prod,ite_eq_left_iff.mpr (by simp),abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),
    div_lt_iff₀ (by positivity),mul_comm u]
  exact h

theorem separated_tags (c : V → Fin χ) (hu : 0 < u)
    (hL : 0 < L) (g : V → Word L)
    (hg : ∀ v w, v ≠ w → |correlation (g v) (g w)| < (L:ℝ)*u) :
    (∀ v w i j, c v ≠ c w ∨ i ≠ j → ⟪tag (c v,i) (g v),tag (c w,j) (g w)⟫_ℝ = 0) ∧
    ∀ v w i j, (v,i) ≠ (w,j) → |⟪tag (c v,i) (g v),tag (c w,j) (g w)⟫_ℝ| < u := by
  constructor
  · intro v w i j h
    exact tag_zero _ _ _ _ (by simp;tauto)
  intro v w i j he
  by_cases h : (c v,i) = (c w,j)
  · have hw : v ≠ w := fun hv => he (Prod.ext hv (Prod.mk.inj h).2)
    rw [h]
    exact tag_small _ hL (hg v w hw)
  rwa [tag_zero _ _ _ _ h,abs_zero]

end BoundaryDomains.Bounds.Anchor
