import Statement.Inverse.ScalarExtension.SquareCitation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.CharP.IntermediateField

/-! # Positivity at every real embedding of a spectral field -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

open IntermediateField
variable {x : ℝ}

theorem generator_root {p : ℚ[X]} (hx : aeval x p = 0)
    (σ : ℚ⟮x⟯ →ₐ[ℚ] ℝ) : aeval (σ (AdjoinSimple.gen ℚ x)) p = 0 := by
  rw [aeval_algHom_apply,aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ x hx)
    (aeval_gen_minpoly ℚ x),map_zero]

theorem ratio_all {p : ℚ[X]} (hx : aeval x p = 0) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
    (hr : ∀ y : ℝ, aeval y p = 0 → y ∈ Set.Icc (0:ℝ) 1)
    (σ : ℚ⟮x⟯ →ₐ[ℚ] ℝ) :
    0 < σ ((1-AdjoinSimple.gen ℚ x)/AdjoinSimple.gen ℚ x) := by
  let a := AdjoinSimple.gen ℚ x
  have h₀ : σ a ≠ 0 := by
    rw [map_ne_zero_iff σ σ.injective]
    exact fun h => hx₀ (congrArg Subtype.val h)
  have h₁ : σ a ≠ 1 := by
    rw [← map_one σ]
    exact fun h => hx₁ (congrArg Subtype.val (σ.injective h))
  obtain ⟨hl,hu⟩ := hr _ (generator_root hx σ)
  rw [map_div₀,map_sub,map_one]
  exact div_pos (sub_pos.mpr (hu.lt_of_ne h₁)) (hl.lt_of_ne (Ne.symm h₀))

theorem spectral_field_values (hi : IsIntegral ℚ x) (b : ℚ⟮x⟯) :
    ∃ f : ℚ[X], aeval x f = (b:ℝ) := by
  obtain ⟨f,hf⟩ := (adjoin.powerBasis hi).exists_eq_aeval' b
  refine ⟨f,?_⟩
  rw [hf]
  exact aeval_algHom_apply (ℚ⟮x⟯).val (adjoin.powerBasis hi).gen f

end BoundaryDomains.Factor
