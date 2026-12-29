import Theoretical.Inverse.RateWriter.LadderWriter

/-! # Exact size of the exceptional coordinate in the two rate constructions -/

noncomputable section
namespace BoundaryDomains.Rates

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {m k : ℕ}

theorem signal_linear (hm : 0 < m) (r : ℚ) (n : ℕ) :
    signal m 1 r n = (r:ℝ)^n := by
  induction n with
  | zero => rw [signal_zero,pow_zero]
  | succ n ih => rw [signal_next hm,ih,pow_one,pow_succ']

theorem signal_geometric (hm : 0 < m) (k n : ℕ) (r : ℚ) :
    signal m k r n = (r:ℝ)^(∑ j ∈ range n, k^j) := by
  induction n with
  | zero => simp [signal_zero]
  | succ n ih =>
    rw [signal_next hm,ih,← pow_mul,Finset.sum_range_succ',pow_zero,pow_succ]
    simp only [pow_succ,← Finset.sum_mul]
    ring

theorem signal_power (hm : 0 < m) (hk : 1 < k) (n : ℕ) :
    signal m k (1/2) n = (1/2:ℝ)^((k^n-1)/(k-1)) := by
  have hg : (∑ i ∈ range n, k^i) * (k-1) = k^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul,ih,Nat.mul_sub_left_distrib,mul_one,← pow_succ]
      have hn : 1 ≤ k^n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
      have hn' : k^n ≤ k^(n+1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [signal_geometric hm,← hg,Nat.mul_div_cancel _ (by omega)]
  norm_num

end BoundaryDomains.Rates
