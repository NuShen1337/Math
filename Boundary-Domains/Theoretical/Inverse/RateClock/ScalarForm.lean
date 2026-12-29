import Theoretical.Inverse.RateClock.LadderBound
import Theoretical.Inverse.Clocks.ClockPair

/-! # Comparing the closing equation in the two ordered bases -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem form_compare (ha : 0 ≤ A) (ha' : A ≤ 1) (hb : 0 ≤ B) (hc : 0 ≤ (r:ℝ))
    (hs : ‖B - (r:ℂ) • A^k‖ ≤ t) (i : Fin d) :
    |values hb.posSemidef.isHermitian i - (r:ℝ)*(values ha.posSemidef.isHermitian i)^k| ≤ t := by
  let u := ha.posSemidef.isHermitian
  let v := hb.posSemidef.isHermitian
  let q := fun j => (r:ℝ)*(values u j)^k
  have hg : Monotone q := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ hc
    apply pow_le_pow_left₀ _ (values_mono u hij)
    exact (value_window ha ha' i).1
  have he : ‖form v.eigenvectorUnitary (values v) - form u.eigenvectorUnitary q‖ ≤ t := by
    unfold q
    rw [form_smul,form_pow,← represent u,← represent v,Complex.ofReal_ratCast]
    exact hs
  have h₁ := form_norm_le (values_mono v) hg he i
  rw [norm_sub_rev] at he
  have h₂ := form_norm_le hg (values_mono v) he i
  change |values v i - q i| ≤ t
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end BoundaryDomains.Rates
