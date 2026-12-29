import Statement.Bounds.Anchors.LabelData
import Theoretical.Bounds.Anchors.SignAxis

/-! # The paired coordinates have zero sum and separate the color and sign blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem coord_count (χ L : ℕ) : Fintype.card (Coord χ L) = 4*χ*L := by
  simp [Coord]
  ring

theorem ones_inner {ι : Type} [Fintype ι] (x : Row ι) : ⟪ones ι,x⟫_ℝ = ∑ i, x i := by
  simp [ones,PiLp.inner_apply]

theorem pattern_zero (p : Fin χ × Bool) (x : Word L) :
    ⟪ones (Coord χ L),pattern p x⟫_ℝ = 0 := by
  rw [ones_inner,Fintype.sum_prod_type]
  refine sum_eq_zero fun q _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases he : q = p <;> simp [pattern,he,sign]

theorem pattern_prod (p q : Fin χ × Bool) (x y : Word L) :
    ⟪pattern p x,pattern q y⟫_ℝ = if p = q then 2*correlation x y else 0 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_eq_single p]
  · rw [Fintype.sum_prod_type]
    by_cases he : p = q
    · subst q
      rw [ite_eq_left_iff.mpr (by simp),correlation,Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      cases h₁ : x i <;> cases h₂ : y i <;> norm_num [pattern,sign,h₁,h₂]
    simp [pattern,he]
  · intro j _ hj
    simp [pattern,hj]
  simp

end BoundaryDomains.Bounds.Anchor
