import Theoretical.Inverse.Clifford.RealTriple
import Theoretical.Inverse.Clifford.ImaginaryTriple
import Theoretical.Inverse.Clifford.BlockQuad
import Theoretical.Inverse.Clifford.FourGram
import Paper.Inverse.AverageOrders.LeastMultiplier

/-! # II.18.1. A whole-space mean over each of the four fields -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem field_mean (siegel : SiegelFourSquares) (F : Coeff) : AverageOrder F (multiplier F) := by
  cases F with
  | complex => exact complex_average
  | real => exact real_average
  | rational =>
    obtain ⟨ht,ha⟩ := real_three .rational
    obtain ⟨hr,he⟩ := extend_rules ht ha
    exact mean_from_four siegel (Or.inl rfl) (extendTriple realTriple) hr he
  | gaussian =>
    obtain ⟨ht,ha⟩ := imaginary_three
    obtain ⟨hr,he⟩ := extend_rules ht ha
    exact mean_from_four siegel (Or.inr rfl) (extendTriple imaginaryTriple) hr he

theorem minimum_mean (siegel : SiegelFourSquares) (F : Coeff) :
    IsLeast {k : ℕ | 0 < k ∧ AverageOrder F k} (multiplier F) := by
  refine ⟨⟨?_,field_mean siegel F⟩,fun k h => scalar_minimum h.1 h.2⟩
  cases F <;> decide

end BoundaryDomains.Factor
