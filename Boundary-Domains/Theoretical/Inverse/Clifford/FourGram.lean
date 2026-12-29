import Theoretical.Inverse.Clifford.FourSum
import Theoretical.Inverse.NumberField.PolynomialGram
import Theoretical.Inverse.Clifford.FinalMean

/-! # The whole-space construction from a field of coefficients and four generators -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem mean_from_four (siegel : SiegelFourSquares)
    (hF : F = .rational ∨ F = .gaussian) (g : Fin 4 → Square k)
    (hr : ∀ i, Entries F (g i) ∧ (g i)ᴴ = -g i ∧ g i * g i = -1)
    (he : ∀ i j, i < j → g i * g j = -(g j * g i)) : AverageOrder F k := by
  intro d hd C hc hn
  let M := Cᴴ*C
  obtain ⟨H,hf,hs,hm,hh,hq⟩ := four_gram_squares siegel hd hF hc hn (M := M) rfl
  have ht (i) := tensor_entries (hf i) (hr i).1
  have hj : Entries F (skewTensor H g) := (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
  refine skew_average (repeat_field k hc) hj (skew_tensor_star hs (fun i => (hr i).2.1))
    (M := repeatMap k M) ?_ (skew_tensor_comm g hm) ?_
  · rw [show M = Cᴴ*C from rfl,repeat_mul,repeat_star]
  · rw [skew_square hh (fun i => (hr i).2.2) he,sub_neg_eq_add]
    have he' := congrArg (repeatMap k) hq
    rw [repeat_mul,repeat_mul,repeat_eq,repeat_eq k (1+_+_+_+_)] at he'
    have ho : amplify k (1 : Square d) = 1 := repeat_one k d
    simp only [repeat_eq,map_add,ho,add_assoc] at he' ⊢
    exact he'

end BoundaryDomains.Factor
