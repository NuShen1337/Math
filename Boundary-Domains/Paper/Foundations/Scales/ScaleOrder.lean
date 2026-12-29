import Theoretical.Foundations.Scales.ScaleParity

/-! # Volume I, Lemma 24.3 by cancelling scaled orthogonal summands -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem scale_order (hf : F = .rational ∨ F = .gaussian) {T : Square d}
    (ht : ∀ i j, F.admits (T i j)) (h : Tᴴ*T = (3:ℂ) • (1 : Square d)) :
    copies F ∣ d := by
  have hs : HasScale F 3 d := ⟨T,ht,by simpa using h⟩
  rcases hf with rfl|rfl
  · exact rational_four (by norm_num) no_three hs
  · exact gaussian_even (by norm_num) no_three hs

end BoundaryDomains.Factor
