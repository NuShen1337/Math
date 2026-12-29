import Statement.Inverse.Shortening.EquationData
import Theoretical.Inverse.Averages.BalancedValue
import Theoretical.Inverse.Words.WordTerms

/-! # Clearing denominators before averaging -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem midpoint_same (X : Table V d) (a : Atom V) : midpoint (a,a) X = a.read X := by
  unfold midpoint
  rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem signed_value (X : Table V d) (a : ℤ) (x : Atom V) :
    (a.natAbs:ℂ) • midpoint (signed a x) X = (a:ℂ) • x.read X := by
  rw [signed]
  split
  · rename_i h
    rw [midpoint_same,← Int.cast_natCast,Int.natAbs_of_nonneg h]
  · rename_i h
    rw [midpoint_same,atom_neg,← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h),
      Int.cast_neg,neg_smul,smul_neg,neg_neg]

theorem terms_value (X : Table V d) (f : Expr V) :
    original (terms f) X = eval X f := by
  rw [← expand_value,polynomial,sum_finite_list]
  rfl

variable [Fintype I] (S : I → Term V)

theorem denom_pos : 0 < denom S := by
  exact Finset.prod_pos fun _ _ => Rat.den_pos _

theorem scale_pos : 0 < scale S := by
  unfold scale
  have h := denom_pos S
  positivity

theorem cleared_coefficient (i : I) :
    (integer S i:ℂ) = (denom S:ℂ) * ((S i).1:ℂ) := by
  have hd : (S i).1.den ∣ denom S :=
    Finset.dvd_prod_of_mem (fun j => (S j).1.den) (Finset.mem_univ i)
  have h := congrArg (fun q : ℚ => (q:ℂ)) (Rat.den_mul_eq_num (S i).1)
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at h
  rw [integer,Int.cast_mul,Int.cast_natCast,← h,← mul_assoc,← Nat.cast_mul,
    Nat.div_mul_cancel hd]

theorem average_value [IndexOrder I] (Z : Table (V ⊕ Bundle (chains S)) d) :
    (average S).value Z = (scale S:ℂ) • recorded S Z := by
  have h : (2:ℂ)^depth (multiplicity S) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← inv_smul_smul₀ h ((average S).value Z),average,balanced_value,recorded,scale,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat,
    div_eq_inv_mul, mul_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [multiplicity,leaves,signed_value,cleared_coefficient,mul_smul]

end BoundaryDomains.Short
