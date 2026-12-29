import Paper.Bounds.StackedInputs.SharedLattice

/-! # The common quotient gives the exact correction for two simultaneous inputs -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

theorem pair_correction (S T : Block ℚ d d) (p : ℕ) [hp : Fact p.Prime] :
    Nat.log p (inputs S p ⊓ inputs T p).index +
        Nat.log p (inputs S p ⊔ inputs T p).index =
      length S p + length T p := by
  let H := inputs S p
  let K := inputs T p
  have h : (H ⊓ K).index * (H ⊔ K).index = p ^ (length S p + length T p) := by
    rw [pow_add,← index_power,← index_power,AddSubgroup.index_inf,mul_right_comm]
    rw [← AddSubgroup.relIndex_sup_left K H,AddSubgroup.relIndex_mul_index le_sup_left]
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd_of_mul_right_eq _ h)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd_of_mul_left_eq _ h)
  rw [ha,hb,← pow_add] at h
  change Nat.log p (H ⊓ K).index + Nat.log p (H ⊔ K).index = _
  rw [ha,hb,Nat.log_pow hp.out.one_lt,Nat.log_pow hp.out.one_lt]
  simpa only [Nat.log_pow hp.out.one_lt] using congrArg (Nat.log p) h

end BoundaryDomains.Bounds.LocalIndex
