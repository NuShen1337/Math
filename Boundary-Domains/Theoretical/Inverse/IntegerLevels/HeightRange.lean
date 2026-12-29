import Statement.Inverse.Interpolation.InterpolateData
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic

/-! # Exact dyadic intervals for a one-based position -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

variable {i j : ℕ}

theorem height_bounds (hi : 0 < i) (hu : i ≤ d) :
    2^(height d i)*i ≤ d ∧ d < 2^(height d i+1)*i := by
  have hh : 0 < d/i := Nat.div_pos hu hi
  exact ⟨(Nat.le_div_iff_mul_le hi).mp (Nat.pow_log_le_self 2 hh.ne'),
    (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)⟩

theorem height_exact (hi : 0 < i) (hl : 2^j*i ≤ d) (hu : d < 2^(j+1)*i) :
    height d i = j := by
  exact Nat.log_eq_of_pow_le_of_lt_pow ((Nat.le_div_iff_mul_le hi).mpr hl)
    ((Nat.div_lt_iff_lt_mul hi).mpr hu)

theorem height_large (hi : 0 < i) (hu : i ≤ d) (hv : d < 2*i) :
    height d i = 0 :=
  height_exact hi (by simpa using hu) (by simpa using hv)

theorem height_power (hi : 0 < i) (hu : i ≤ d) : 2^(height d i) ≤ d :=
  (Nat.le_mul_of_pos_right _ hi).trans (height_bounds hi hu).1

theorem parent_position (hi : 0 < i) :
    0 < (i+1)/2 ∧ (i+1)/2 ≤ i ∧ i ≤ 2*((i+1)/2) ∧ 2*((i+1)/2) ≤ i+1 := by omega

theorem parent_height (hi : 0 < i) (hu : i ≤ d) :
    height d ((i+1)/2) = height d i ∨ height d ((i+1)/2) = height d i + 1 := by
  obtain ⟨hp,hq,hr,_⟩ := parent_position hi
  obtain ⟨hl,hh⟩ := height_bounds hi hu
  by_cases h : d < 2^(height d i+1)*((i+1)/2)
  · exact Or.inl (height_exact hp ((Nat.mul_le_mul_left _ hq).trans hl) h)
  · refine Or.inr (height_exact hp (le_of_not_gt h) (hh.trans_le ?_))
    rw [pow_succ _ (_+1),mul_assoc]
    exact Nat.mul_le_mul_left _ hr

end BoundaryDomains.Clock.Curve
