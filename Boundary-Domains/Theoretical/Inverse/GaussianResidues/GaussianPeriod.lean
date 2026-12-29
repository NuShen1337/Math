import Theoretical.Inverse.GaussianResidues.GaussianStep

/-! # Each full period contributes every root exactly once -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial RootTable

variable {q n k s l p m : ℕ} {K : Type} [Field K] [Fintype K]

theorem gaussian_block {R : Type*} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z s) (hs : 0 < s) :
    (∏ i ∈ range s, (X-C (z^i))) = X^s - 1 := by
  have : NeZero s := ⟨hs.ne'⟩
  have he : nthRootsFinset s (1:R) = (range s).image (fun i => z^i) := by
    ext w
    rw [mem_nthRootsFinset hs,mem_image]
    simp only [mem_range]
    exact ⟨hz.eq_pow_of_pow_eq_one,fun ⟨i,_,hi⟩ => by
      subst w
      rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]⟩
  rw [X_pow_sub_one_eq_prod hs hz,he,prod_image]
  exact fun i hi j hj => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj)

theorem gaussian_blocks {R : Type*} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z s) (hs : 0 < s) (n : ℕ) :
    (∏ i ∈ range (n*s), (X-C (z^i))) = (X^s - 1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,prod_range_add,ih,pow_succ]
    have he : z^(n*s) = 1 := by rw [mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    simp_rw [pow_add,he,one_mul]
    rw [gaussian_block hz hs]

end BoundaryDomains.Phase
