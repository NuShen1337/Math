import Theoretical.Bounds.HeightBase.IntegralCoordinates

/-! # Invariance of the normalized logarithmic height -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L]

theorem logarithm_extension (x : K) :
    logHeight₁ (algebraMap K L x) = (finrank K L:ℝ) * logHeight₁ x := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [logHeight₁_eq_log_mulHeight₁,logHeight₁_eq_log_mulHeight₁]
  change log (mulHeight₁ (algebraMap K L ((a:K)/(b:K)))) =
    (finrank K L:ℝ) * log (mulHeight₁ ((a:K)/(b:K)))
  rw [tuple_division a b (nonZeroDivisors.ne_zero hb),log_pow]

theorem normalized_extension (x : K) :
    logHeight₁ (algebraMap K L x) / (finrank ℚ L : ℝ) =
      logHeight₁ x / (finrank ℚ K : ℝ) := by
  have hd : (finrank K L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [logarithm_extension,← finrank_mul_finrank ℚ K L,Nat.cast_mul,
    mul_comm (finrank K L:ℝ),mul_div_mul_right _ _ hd]

end BoundaryDomains.Bounds.LogPotential
