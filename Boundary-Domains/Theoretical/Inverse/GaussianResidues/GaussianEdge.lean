import Theoretical.Inverse.GaussianResidues.GaussianStep

/-! # Both extreme coefficients of the geometric product -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial RootTable

variable {q n k s l p m : ℕ} {K : Type} [Field K] [Fintype K]

theorem gaussian_top (hq : 1 < q) (n : ℕ) : gaussian q n n = 1 := by
  exact Nat.div_self (reduced_pos hq le_rfl)

theorem gaussian_poly_monic {R : Type*} [CommRing R] [Nontrivial R] (z : R) (n : ℕ) :
    (∏ i ∈ range n, (X-C (z^i))).coeff n = 1 := by
  have hm (i) (_hi : i ∈ range n) : (X-C (z^i)).Monic := monic_X_sub_C _
  have h := (monic_prod_of_monic _ _ hm).coeff_natDegree
  simpa only [natDegree_prod_of_monic _ _ hm,natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,
    mul_one] using h

theorem gaussian_poly_zero {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (∏ i ∈ range n, (X-C (z^i))).coeff 0 = (-1)^n * z^(n.choose 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C,ih,
      Nat.choose_succ_succ,Nat.choose_one_right,pow_add,pow_succ]
    ring

end BoundaryDomains.Phase
