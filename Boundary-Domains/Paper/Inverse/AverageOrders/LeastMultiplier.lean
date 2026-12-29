import Theoretical.Inverse.AverageOrders.ComplexOne
import Theoretical.Inverse.AverageOrders.RealDoubling
import Theoretical.Inverse.AverageOrders.ScalarOrders

/-! # Sharp orders over the real and complex fields and the rational lower bounds -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Matrix.Norms.L2Operator Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem least_continuous (h : F = .real ∨ F = .complex) :
    IsLeast {k : ℕ | 0 < k ∧ AverageOrder F k} (multiplier F) := by
  refine ⟨?_,fun _ hk => scalar_minimum hk.1 hk.2⟩
  rcases h with rfl|rfl
  · exact ⟨by decide,real_average⟩
  · exact ⟨by decide,complex_average⟩

theorem rational_average_lower :
    (∀ k, 0 < k → AverageOrder .rational k → 8 ≤ k) ∧
    (∀ k, 0 < k → AverageOrder .gaussian k → 4 ≤ k) := by
  exact ⟨fun _ => scalar_minimum,fun _ => scalar_minimum⟩

end BoundaryDomains.Factor
