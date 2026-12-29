import Theoretical.Inverse.GaussianResidues.GaussianEdge

/-! # A coefficient formula valid after reduction in any characteristic -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial RootTable

variable {q n k s l p m : ℕ} {K : Type} [Field K] [Fintype K]

theorem gaussian_coefficient {R : Type*} [CommRing R] [Nontrivial R]
    (K : Type) [Field K] [Fintype K] (hK : Nat.card K = q) (hk : k ≤ n) :
    (∏ i ∈ range n, (X-C ((q:R)^i))).coeff k =
      (-1)^(n-k) * (q:R)^((n-k).choose 2) * (gaussian q n k:R) := by
  have hq : 1 < q := by rw [← hK,Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  induction n generalizing k with
  | zero =>
    have h₀ : k = 0 := by omega
    subst k
    simp [gaussian_top hq]
  | succ n ih =>
    rcases hk.eq_or_lt with h|h
    · subst k
      rw [gaussian_poly_monic,gaussian_top hq]
      simp
    cases k with
    | zero => rw [gaussian_poly_zero]; simp [gaussian,reduced]
    | succ k =>
      have ht : k < n := by omega
      have hb : (n-k).choose 2 + (k+1) = (n-(k+1)).choose 2 + n := by
        rw [show n-k = n-(k+1)+1 by omega,Nat.choose_succ_succ,Nat.choose_one_right]
        change (n-(k+1)) + (n-(k+1)).choose 2 + (k+1) = (n-(k+1)).choose 2 + n
        omega
      have he : (q:R)^((n-k).choose 2) * q^(k+1) =
          (q:R)^((n-(k+1)).choose 2) * q^n := by rw [← pow_add,← pow_add,hb]
      have hs : (-1:R)^(n-k) = -(-1:R)^(n-(k+1)) := by
        rw [show n-k = n-(k+1)+1 by omega,pow_succ]
        ring
      rw [prod_range_succ,coeff_mul_X_sub_C,ih ht.le,ih ht,
        gaussian_step K hK ht,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
        Nat.add_sub_add_right,hs]
      linear_combination (-1:R)^(n-(k+1)) * (gaussian q n (k+1):R) * he

end BoundaryDomains.Phase
