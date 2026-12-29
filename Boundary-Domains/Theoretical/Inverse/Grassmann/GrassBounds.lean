import Theoretical.Inverse.Grassmann.GrassCount

/-! # A positive order bounded by the number of arrays -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

theorem size_gt_one [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m) :
    1 < size p m := by
  exact one_lt_pow₀ (Fact.out (p := p.Prime) : p.Prime).one_lt (period_pos hc hm).ne'

theorem planes_positive [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m)
    (hk : k ≤ 6*m) : 0 < planeOrder p m k := by
  have h := reduced_pos (size_gt_one hc hm) hk
  rw [short_factors hc hm hk] at h
  exact Nat.pos_of_mul_pos_right h

theorem planes_bound (p m : ℕ) (k : ℕ) : planeOrder p m k ≤ size p m ^ (6*m*k) := by
  exact (Nat.div_le_self _ _).trans (reduced_upper _ _ _)

theorem planes_upper [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m)
    (hk : k ≤ 6) : planeOrder p m k ≤ size p m ^ (36*m) := by
  refine (planes_bound p m k).trans (Nat.pow_le_pow_right
    (Nat.zero_lt_of_lt (size_gt_one hc hm)) ?_)
  nlinarith

theorem line_order [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m) :
    size p m ^ (6*m) - 1 = planeOrder p m 1 * (size p m - 1) := by
  simpa [reduced] using short_factors hc hm (show 1 ≤ 6*m by omega)

theorem lines_to_period [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m) :
    phaseOrder p m = planeOrder p m 1 * ((size p m - 1)/m) := by
  have hd := period_congruence (Fact.out (p := p.Prime) : p.Prime).pos m
  rw [phaseOrder,line_order hc hm,Nat.mul_div_assoc _ hd]

theorem period_copies [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m) :
    0 < (size p m-1)/m := by
  have hd := period_congruence (Fact.out (p := p.Prime) : p.Prime).pos m
  exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (size_gt_one hc hm)) hd) hm

end BoundaryDomains.Phase
