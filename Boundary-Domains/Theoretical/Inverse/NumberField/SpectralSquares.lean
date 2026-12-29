import Theoretical.Inverse.NumberField.LocalSquares

/-! # Simultaneous choice on a finite spectrum, including conjugate roots -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem price_congr {x : ℝ} {f g : Fin 4 → ℚ[X]}
    (he : ∀ i, aeval x (f i) = aeval x (g i)) :
    aeval x (pricePolynomial f) = aeval x (pricePolynomial g) := by
  simp only [pricePolynomial,map_sub,map_mul,map_add,map_pow,he]

theorem simultaneous_squares (siegel : SiegelFourSquares)
    {p : ℚ[X]} (hp : p ≠ 0) (hr : ∀ y : ℝ, aeval y p = 0 → y ∈ Set.Icc (0:ℝ) 1)
    (s : Finset ℝ) (hs : ∀ x ∈ s, aeval x p = 0) :
    ∃ f : Fin 4 → ℚ[X], ∀ x ∈ s, aeval x (pricePolynomial f) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨f,hf⟩ := ih fun y hy => hs y (mem_insert_of_mem hy)
    have hx' := hs x (mem_insert_self ..)
    have hi : IsIntegral ℚ x := IsAlgebraic.isIntegral (show IsAlgebraic ℚ x from ⟨p,hp,hx'⟩)
    let D := ∏ y ∈ s, minpoly ℚ y
    by_cases hd : aeval x D = 0
    · simp only [D,map_prod,prod_eq_zero_iff] at hd
      obtain ⟨y,hy,hz⟩ := hd
      exact ⟨f,(forall_mem_insert _ _ _).mpr
        ⟨aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ y (hf y hy)) hz,hf⟩⟩
    obtain ⟨g,hg⟩ := local_squares siegel hi hx' hr
    choose r h using fun i => correct_value hi D (f i) (g i) hd
    refine ⟨fun i => f i+D*r i,(forall_mem_insert _ _ _).mpr ⟨(price_congr h).trans hg,?_⟩⟩
    intro y hy
    have he : aeval y D = 0 := by
      unfold D
      rw [map_prod]
      exact prod_eq_zero hy (minpoly.aeval ℚ y)
    exact (price_congr (g := f) fun i => by simp [he]).trans (hf y hy)

end BoundaryDomains.Factor
