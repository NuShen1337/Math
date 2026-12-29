import Theoretical.Inverse.PrimeBounds.PrimeThreshold
import Theoretical.Inverse.Grassmann.GrassBounds

/-! # The prime product loses at most the characteristic -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem erase_characteristic (p n : ℕ) :
    Chebyshev.theta n ≤ log p + log ((↑(∏ m ∈ (Nat.primesLE n).erase p,m):ℝ)) := by
  have h : ∀ m ∈ (Nat.primesLE n).erase p, (m:ℝ) ≠ 0 := fun m hm => by
    exact_mod_cast (Nat.mem_primesLE.mp (mem_erase.mp hm).2).2.ne_zero
  rw [prime_log_eq,Nat.cast_prod,log_prod h]
  by_cases hp : p ∈ Nat.primesLE n
  · exact (add_sum_erase (Nat.primesLE n) (fun m : ℕ => log (m:ℝ)) hp).symm.le
  rw [erase_eq_of_notMem hp]
  exact le_add_of_nonneg_left (log_natCast_nonneg _)

theorem prime_period_bound [Fact p.Prime] (hm : m.Prime) (he : m ≠ p) :
    0 < phaseOrder p m ∧ period p m ≤ m-1 ∧
    log (phaseOrder p m:ℝ) ≤ 6 * m * period p m * log p := by
  have hc := (Nat.coprime_primes (Fact.out (p := p.Prime)) hm).mpr he.symm
  have h : 0 < phaseOrder p m := by
    rw [lines_to_period hc hm.pos]
    exact Nat.mul_pos (planes_positive hc hm.pos (by have := hm.pos; omega))
      (period_copies hc hm.pos)
  have hr := period_totient hc
  rw [Nat.totient_prime hm] at hr
  refine ⟨h,Nat.le_of_dvd (Nat.sub_pos_of_lt hm.one_lt) hr,?_⟩
  have hl : phaseOrder p m ≤ size p m ^ (6*m) :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  refine (log_le_log (by exact_mod_cast h : (0:ℝ)<phaseOrder p m)
    (show (phaseOrder p m:ℝ) ≤ ↑(size p m ^ (6*m)) by exact_mod_cast hl)).trans_eq ?_
  rw [size,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
  ring

end BoundaryDomains.Phase
