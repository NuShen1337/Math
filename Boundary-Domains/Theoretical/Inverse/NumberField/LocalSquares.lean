import Theoretical.Inverse.NumberField.PositiveNumber

/-! # Four polynomial squares at one root and a correction vanishing at earlier roots -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

open IntermediateField
variable {x : ℝ} {p : ℚ[X]}

theorem SiegelFourSquares.including_zero (siegel : SiegelFourSquares)
    (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (a : K)
    (ha : ∀ σ : K →ₐ[ℚ] ℝ, 0 < σ a) : ∃ u v w z : K, a = u^2 + v^2 + w^2 + z^2 := by
  by_cases h : a = 0
  · exact ⟨0,0,0,0,by simp [h]⟩
  · exact siegel K a h ha

theorem local_squares (siegel : SiegelFourSquares)
    (hi : IsIntegral ℚ x) (hx : aeval x p = 0)
    (hr : ∀ y : ℝ, aeval y p = 0 → y ∈ Set.Icc (0:ℝ) 1) :
    ∃ f : Fin 4 → ℚ[X], aeval x (pricePolynomial f) = 0 := by
  by_cases h₀ : x = 0
  · exact ⟨fun _ => 0,by simp [pricePolynomial,h₀]⟩
  by_cases h₁ : x = 1
  · exact ⟨fun _ => 0,by simp [pricePolynomial,h₁]⟩
  let : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hi
  obtain ⟨u,v,w,z,he⟩ := siegel.including_zero ℚ⟮x⟯ _ (ratio_all hx h₀ h₁ hr)
  obtain ⟨a,ha⟩ := spectral_field_values hi u
  obtain ⟨b,hb⟩ := spectral_field_values hi v
  obtain ⟨c,hc⟩ := spectral_field_values hi w
  obtain ⟨e,he'⟩ := spectral_field_values hi z
  have hs : (1-x)/x = (u:ℝ)^2+(v:ℝ)^2+(w:ℝ)^2+(z:ℝ)^2 := by
    have hh := congrArg (ℚ⟮x⟯).val he
    simp only [map_div₀,map_sub,map_one,map_add,map_pow] at hh
    exact hh
  refine ⟨![a,b,c,e],?_⟩
  simp only [pricePolynomial,map_sub,map_mul,map_add,map_pow,map_one,aeval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,ha,hb,hc,he']
  linear_combination -x * ((div_eq_iff h₀).mp hs)

theorem correct_value (hi : IsIntegral ℚ x) (D f g : ℚ[X]) (hd : aeval x D ≠ 0) :
    ∃ r : ℚ[X], aeval x (f+D*r) = aeval x g := by
  let a := AdjoinSimple.gen ℚ x
  obtain ⟨r,hr⟩ := spectral_field_values hi ((aeval a g-aeval a f)/aeval a D)
  change aeval x r = (ℚ⟮x⟯).val ((aeval a g-aeval a f)/aeval a D) at hr
  simp only [map_div₀,map_sub,← aeval_algHom_apply] at hr
  change aeval x r = (aeval x g-aeval x f)/aeval x D at hr
  exact ⟨r,by rw [map_add,map_mul,hr,mul_div_cancel₀ _ hd,add_sub_cancel]⟩

end BoundaryDomains.Factor
