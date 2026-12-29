import Paper.Foundations.Denominators.FixedCost
import Theoretical.Foundations.Denominators.LogBudget

/-! # Volume I, Corollary 9.3. Sharp logarithmic growth in bits -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

open Filter Topology Asymptotics

theorem bit_length [Fintype V] (hd : 0 < d) (hq : optimum .rational E d 0 < τ)
    (hr : τ ≤ optimum .real E d 0) :
    (fun z : ℝ => (bits (minimum E d z τ):ℝ)) =Θ[𝓝[>] 0] (fun z => Real.log (1/z)) := by
  let C : ℝ := (2*(Fintype.card V:ℝ)*d*(Real.log (18*d)/Real.log 2 + 1) + 1)/Real.log 2
  have h : ∀ᶠ z : ℝ in 𝓝[>] 0, Real.log (1/z) ≤ Real.log 2 * (bits (minimum E d z τ):ℝ) ∧
      (bits (minimum E d z τ):ℝ) ≤ C * Real.log (1/z) ∧ 0 ≤ Real.log (1/z) := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num) :
      ∀ᶠ z : ℝ in 𝓝 0, z < 1/2).filter_mono nhdsWithin_le_nhds] with z hz ht
    have hz' : 0 < z := hz
    have hu := (threshold_cost hd hq hr hz' (by linarith)).2
    have hs := bit_bounds hd hz' ht.le hu.1 hu.2
    exact ⟨hs.1,hs.2,Real.log_nonneg ((le_div_iff₀ hz').mpr (by linarith))⟩
  constructor
  · apply IsBigO.of_bound C
    filter_upwards [h] with z hz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (bits (minimum E d z τ)) : (0:ℝ) ≤ _),abs_of_nonneg hz.2.2]
      using hz.2.1
  · apply IsBigO.of_bound (Real.log 2)
    filter_upwards [h] with z hz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (bits (minimum E d z τ)) : (0:ℝ) ≤ _),abs_of_nonneg hz.2.2]
      using hz.1

end BoundaryDomains.GridCost
