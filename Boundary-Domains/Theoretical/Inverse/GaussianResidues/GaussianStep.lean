import Theoretical.Inverse.Grassmann.GrassCount
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.Expand

/-! # The Gaussian Pascal recurrence from ordered frame counts -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial RootTable

variable {q n k s l p m : ℕ} {K : Type} [Field K] [Fintype K]

theorem reduced_successor (q n k : ℕ) :
    reduced q (n+1) (k+1) = (q^(n+1)-1) * reduced q n k := by
  rw [reduced,prod_range_succ',reduced,mul_comm]
  simp only [Nat.add_sub_add_right,Nat.sub_zero]

theorem gaussian_step (K : Type) [Field K] [Fintype K] (hK : Nat.card K = q)
    (hk : k < n) :
    gaussian q (n+1) (k+1) = gaussian q n k + q^(k+1) * gaussian q n (k+1) := by
  have hq : 1 < q := by rw [← hK,Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hf (a b : ℕ) (hb : b ≤ a) :
      gaussian q a b * reduced q b b = reduced q a b := by
    rw [← hK]
    exact (field_factors K hb).symm
  have hr : reduced q n (k+1) = reduced q n k * (q^(n-k)-1) := by rw [reduced,prod_range_succ]; rfl
  have he : q^(n+1)-1 = (q^(k+1)-1) + q^(k+1)*(q^(n-k)-1) := by
    have ha : 1 ≤ q^(n-k) := one_le_pow₀ hq.le
    have hb : 1 ≤ q^(k+1) := one_le_pow₀ hq.le
    rw [Nat.mul_sub_left_distrib,← pow_add,show k+1+(n-k) = n+1 by omega,mul_one]
    have hc := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (show k+1 ≤ n+1 by omega)
    omega
  apply Nat.eq_of_mul_eq_mul_right (reduced_pos hq (le_refl (k+1)))
  rw [hf _ _ (by omega),reduced_successor,add_mul,mul_assoc (q^(k+1)),
    hf _ _ hk,reduced_successor,hr,← mul_assoc (gaussian q n k),
    mul_comm (gaussian q n k),mul_assoc (q^(k+1)-1),hf _ _ hk.le,he]
  ring

end BoundaryDomains.Phase
