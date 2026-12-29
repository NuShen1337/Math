import Statement.Inverse.Shared.SharedData
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.FieldTheory.Separable

/-! # Choosing the orientation of the minimal polynomial -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open Polynomial

theorem oriented_polynomial (ha : IsAlgebraic ℚ x) :
    ∃ g : Polynomial ℚ, aeval x g = 0 ∧ 0 < aeval x (derivative g) := by
  have h₀ := minpoly.aeval ℚ x
  have hd := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero h₀
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨-minpoly ℚ x,by simp [h₀],by simpa using h⟩
  · exact ⟨_,h₀,h⟩

theorem signed_neighborhood (g : Polynomial ℚ) (h₀ : aeval x g = 0)
    (hd : 0 < aeval x (derivative g)) :
    ∀ᶠ y : ℝ in 𝓝 x, aeval y g < 1 ∧ (y < x → aeval y g < 0) ∧
      (x ≤ y → 0 ≤ aeval y g) := by
  let f : ℝ → ℝ := fun y => aeval y g
  have hf : HasDerivAt f (aeval x (derivative g)) x := g.hasDerivAt_aeval x
  have h₁ : ∀ᶠ y in 𝓝 x, f y < 1 :=
    hf.continuousAt.eventually (gt_mem_nhds (show f x < 1 from h₀.trans_lt zero_lt_one))
  have h₂ : ∀ᶠ y in 𝓝[≠] x, 0 < slope f x y := hf.tendsto_slope.eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at h₂
  filter_upwards [h₁,h₂] with y hlt hsl
  refine ⟨hlt,fun h => ?_,fun h => ?_⟩
  · have he := hsl (show y ≠ x from h.ne)
    rw [slope_def_field,show f x = 0 from h₀,sub_zero] at he
    exact ((div_pos_iff.mp he).resolve_left fun h' => (sub_neg.mpr h).not_ge h'.2.le).1
  · rcases h.eq_or_lt with rfl | h
    · exact h₀.ge
    have he := hsl (show y ≠ x from h.ne')
    rw [slope_def_field,show f x = 0 from h₀,sub_zero] at he
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp he).le

end BoundaryDomains.Program
