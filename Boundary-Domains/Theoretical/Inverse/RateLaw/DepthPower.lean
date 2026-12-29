import Theoretical.Inverse.RateLaw.FastSignal
import Theoretical.Inverse.JointCosts.SmallWindows

/-! # Converting a depth to an order for a positive rational exponent -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem fraction {s : ℚ} (hs : 0 < s) :
    ∃ h p : ℕ, 0 < h ∧ 0 < p ∧ (s:ℝ) = (h:ℝ)/p := by
  have hn : 0 < s.num := Rat.num_pos.mpr hs
  have he : (s.num.toNat:ℚ)/s.den = s := by
    rw [show (s.num.toNat:ℚ) = s.num by exact_mod_cast Int.toNat_of_nonneg hn.le,
      s.num_div_den]
  exact ⟨s.num.toNat,s.den,by omega,s.den_pos,by
    simpa using congrArg (fun x : ℚ => (x:ℝ)) he.symm⟩

theorem depth_power (hp : 0 < p) (h n : ℕ) :
    ((radix p:ℝ)^n)^((h:ℝ)/p) = (radix h:ℝ)^n := by
  have h₁ : 0 < (radix p:ℝ) := by exact_mod_cast zero_lt_one.trans (radix_large hp)
  have hs : (radix p:ℝ)^((h:ℝ)/p) = (radix h:ℝ) := by
    simp only [radix,Nat.cast_pow,Nat.cast_ofNat]
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_div_cancel₀ _ (by positivity : (p:ℝ) ≠ 0),Real.rpow_natCast]
  rw [← Real.rpow_natCast_mul h₁.le,mul_comm (n:ℝ),Real.rpow_mul_natCast h₁.le,hs]

theorem gauge_large (u : Bool) : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ gauge u t := by
  filter_upwards [Joint.positive,Joint.small (show 0 < 1/Real.exp 1 by positivity)] with t ht he
  have h₁ : Real.exp 1 ≤ 1/t := by
    rw [le_div_iff₀ ht,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp he
  cases u
  · exact (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans h₁
  · exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (by positivity) h₁)

end BoundaryDomains.Rates
