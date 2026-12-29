import Statement.Inverse.Profiles.CurveData
import Mathlib.Data.Nat.Factorization.Basic

/-! # The first common ancestor of two consecutive binary indices -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem same_ancestor (hd : 0 < d) {m : ℕ} (hm : 0 < m) :
    (d-1)/m = d/m ↔ ¬ m ∣ d := by
  constructor
  · intro h he
    have hh := Nat.mul_div_cancel' he
    have hn := Nat.mul_div_le (d-1) m
    rw [h,hh] at hn
    omega
  · intro h
    apply le_antisymm (Nat.div_le_div_right (Nat.sub_le _ _))
    rw [Nat.le_div_iff_mul_le hm,mul_comm]
    have hu := Nat.mul_div_le d m
    have hv : m*(d/m) ≠ d := fun he => h ⟨_,he.symm⟩
    omega

theorem meet_depth (hd : 0 < d) (j : ℕ) :
    (d-1)/2^j = d/2^j ↔ d.factorization 2 < j := by
  rw [same_ancestor hd (by positivity),Nat.prime_two.pow_dvd_iff_le_factorization hd.ne',not_le]

theorem next_parent (i j : ℕ) : (i/2^j)/2 = i/2^(j+1) := by
  rw [Nat.div_div_eq_div_mul,pow_succ]

theorem binary_meet (hd : 0 < d) :
    (d-1)/2^(d.factorization 2+1) = (d/2)/2^(d.factorization 2) := by
  rw [Nat.div_div_eq_div_mul,← pow_succ']
  exact (meet_depth hd _).mpr (Nat.lt_succ_self _)

end BoundaryDomains.Clock.Curve
