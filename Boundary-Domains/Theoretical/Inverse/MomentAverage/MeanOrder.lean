import Theoretical.Inverse.MomentAverage.FullOrbit
import Statement.Inverse.MixedMoments.MomentData

/-! # Order and real linearity of a finite cyclic mean -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open BoundaryDomains.Moment
open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

omit [StarOrderedRing R] [PartialOrder R] in
theorem orbit_real (n : ℕ) (X W : R) :
    orbit n X W = (n:ℝ)⁻¹ • ∑ j ∈ range n, W^j * X * (star W)^j := by
  rw [orbit,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem orbit_mono (n : ℕ) (W : R) (h : A ≤ B) : orbit n A W ≤ orbit n B W := by
  rw [orbit_real,orbit_real]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  simpa only [star_pow] using star_right_conjugate_le_conjugate h (W^i)

omit [StarOrderedRing R] [PartialOrder R] in
theorem orbit_unit (hn : 0 < n) (hw : W ∈ unitary R) : orbit n 1 W = 1 := by
  have h (j : ℕ) : W^j * (star W)^j = 1 := by
    rw [← star_pow]
    exact (pow_mem hw j).2
  simp only [orbit_real,mul_one,h,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (show (n:ℝ) ≠ 0 by positivity)]

omit [StarOrderedRing R] [PartialOrder R] in
theorem orbit_scale (n : ℕ) (W X : R) (a : ℝ) : orbit n (a • X) W = a • orbit n X W := by
  simp only [orbit_real,mul_smul_comm,smul_mul_assoc,← smul_sum]
  exact smul_comm _ _ _

omit [StarOrderedRing R] [PartialOrder R] in
theorem orbit_add (n : ℕ) (W X Y : R) : orbit n (X+Y) W = orbit n X W + orbit n Y W := by
  simp only [orbit_real,mul_add,add_mul,sum_add_distrib,smul_add]

omit [StarOrderedRing R] [PartialOrder R] in
theorem orbit_sum {ι : Type} (n : ℕ) (W : R) (s : Finset ι) (P : ι → R) :
    orbit n (∑ i ∈ s, P i) W = ∑ i ∈ s, orbit n (P i) W := by
  simp only [orbit_real,mul_sum,sum_mul,← smul_sum]
  rw [sum_comm]

end BoundaryDomains.Tracial
