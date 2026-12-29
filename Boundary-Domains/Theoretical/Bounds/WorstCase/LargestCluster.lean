import Theoretical.Bounds.WorstCase.ClusterSize

/-! # A maximal port count, its strict successor and both square-root bounds -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Finset Filter Topology
open scoped Classical ComplexOrder



theorem largest_cluster (t n : ℕ) (ht : 1 ≤ t) (hn : 2*t ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ t*k*(k-1) ≤ n ∧ n < t*k*(k+1) ∧
      (∀ j, t*j*(j-1) ≤ n → j ≤ k) ∧
      Real.sqrt ((n:ℝ)/(2*t)) < k ∧ (k:ℝ) ≤ Real.sqrt (2*n/t) := by
  let P := fun i : ℕ => t*i*(i-1) ≤ n
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have h₂ : P 2 := by simpa [P,mul_comm] using hn
  let k := Nat.findGreatest P (n+1)
  have hk : 2 ≤ k := Nat.le_findGreatest (by omega : 2 ≤ n+1) h₂
  have hb : t*k*(k-1) ≤ n := Nat.findGreatest_spec (by omega : 2 ≤ n+1) h₂
  have hm (j : ℕ) (hj : t*j*(j-1) ≤ n) : j ≤ k := by
    by_cases hu : 2 ≤ j
    · have hv : j ≤ t*j*(j-1) := by
        simpa using Nat.mul_le_mul (Nat.mul_le_mul_right j ht) (show 1 ≤ j-1 by omega)
      exact Nat.le_findGreatest (by omega : j ≤ n+1) (show P j from hj)
    · omega
  have hs : n < t*k*(k+1) := by
    by_contra! h
    have hv := hm (k+1) (by simpa only [Nat.add_sub_cancel, mul_assoc, mul_comm k (k+1)] using h)
    omega
  have hx : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (n:ℝ) < t*k*((k:ℝ)+1) := by exact_mod_cast hs
  have hl : (t:ℝ)*k*((k:ℝ)-1) ≤ n := by
    have e := Nat.cast_le (α := ℝ) |>.mpr hb
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at e
    exact e
  refine ⟨k,hk,hb,hs,hm,?_,?_⟩
  · rw [Real.sqrt_lt (by positivity) (by linarith),div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)*k by positivity) (show 0 ≤ (k:ℝ)-1 by linarith)]
  · rw [Real.le_sqrt (by positivity) (by positivity),le_div_iff₀ ht']
    nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)*k by positivity) (show 0 ≤ (k:ℝ)-2 by linarith)]

theorem min_scale (k A ε : ℝ) (hk : 1 ≤ k) (ha : 0 ≤ A) (he : 0 < ε) :
    1/(1+A) * min k (1/ε) ≤ k/(1+A*(k-1)*ε) := by
  have hp : 0 < 1+A*(k-1)*ε := by have := sub_nonneg.mpr hk; positivity
  have hk' : 0 < k := by linarith
  rw [le_div_iff₀ hp,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  have h₁ : min k (1/ε) ≤ k := min_le_left _ _
  have h₂ : min k (1/ε)*ε ≤ 1 := (le_div_iff₀ he).mp (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha (sub_nonneg.mpr hk))]

end BoundaryDomains.Bounds.Worst
