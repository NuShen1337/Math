import Theoretical.Bounds.LocalIndex.LocalQuotient
import Theoretical.Bounds.Smith.MaxPole
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Volume III, Proposition 11.1. Pole depth and the index of the input lattice -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

theorem smith_index (D : Factors T.num r) (p : ℕ) [hp : Fact p.Prime] :
    T.den.factorization p = univ.sup (fun i => (-exponent D p i).toNat) ∧
    (inputs T p).index = p ^ (∑ i, (-exponent D p i).toNat) ∧
    length T p = ∑ i, (-exponent D p i).toNat := by
  have h : pole D p = (fun i => (-exponent D p i).toNat) := funext (depth_exp D p)
  rw [← h]
  exact ⟨(max_pole D hp.out).symm,input_index D p,index_log D p⟩

theorem diagonal_poles (T : Block ℚ d d) :
    ∃ r, ∃ D : Factors T.num r, r = T.rank ∧ ∀ (p : ℕ) [Fact p.Prime],
      T.den.factorization p = univ.sup (fun i => (-exponent D p i).toNat) ∧
      (inputs T p).index = p ^ (∑ i, (-exponent D p i).toNat) ∧
      length T p = ∑ i, (-exponent D p i).toNat := by
  obtain ⟨r,⟨D⟩⟩ := integral_factors T.num
  exact ⟨r,D,factor_count D,fun p _ => smith_index D p⟩

theorem index_bounds (T : Block ℚ d d) (p : ℕ) :
    T.den.factorization p ≤ costAt T p ∧ costAt T p ≤ T.rank * T.den.factorization p := by
  by_cases hp : p.Prime
  · obtain ⟨r,⟨D⟩⟩ := integral_factors T.num
    rw [cost_log D hp]
    exact sum_pole D hp
  · simp [costAt,hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem index_support (T : Block ℚ d d) :
    Function.support (costAt T) ⊆ (T.den.factorization.support : Set ℕ) := by
  intro p hp
  change costAt T p ≠ 0 at hp
  apply Finsupp.mem_support_iff.mpr
  intro h
  have ht := (index_bounds T p).2
  rw [h,mul_zero] at ht
  exact hp (by omega)

theorem index_price (T : Block ℚ d d) :
    let C := ∑ p ∈ T.den.factorization.support, (costAt T p:ℝ) * Real.log p
    Real.log T.den ≤ C ∧ C ≤ T.rank * Real.log T.den := by
  intro C
  have h : Real.log T.den =
      ∑ p ∈ T.den.factorization.support, (T.den.factorization p:ℝ) * Real.log p :=
    Real.log_nat_eq_sum_factorization T.den
  unfold C
  rw [h,Finset.mul_sum]
  constructor
  · exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (index_bounds T p).1) (Real.log_natCast_nonneg p)
  · apply sum_le_sum
    intro p _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (index_bounds T p).2)
      (Real.log_natCast_nonneg p)

end BoundaryDomains.Bounds.LocalIndex
