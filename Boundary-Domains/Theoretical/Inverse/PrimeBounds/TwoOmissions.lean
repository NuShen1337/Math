import Theoretical.Inverse.PrimeBounds.PrimeThreshold
import Theoretical.Inverse.PhaseRates.PrimeScale

/-! # Logarithmic cost of the small primes, the characteristic and two deletions -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem omit_log (S : Finset ℕ) (p : ℕ) :
    (∑ m ∈ S, log (m:ℝ)) ≤ log p + ∑ m ∈ S.erase p, log (m:ℝ) := by
  by_cases h : p ∈ S
  · exact (add_sum_erase S (fun m : ℕ => log (m:ℝ)) h).symm.le
  rw [erase_eq_of_notMem h]
  exact le_add_of_nonneg_left (log_natCast_nonneg _)

theorem omitted_pool (p L : ℕ) :
    pool p L = (((Nat.primesLE L).erase 2).erase 3).erase p := by
  ext m
  simp only [pool_spec,mem_erase,Nat.mem_primesLE]
  have he (hm : m.Prime) (h₂ : m ≠ 2) (h₃ : m ≠ 3) : 5 ≤ m := by
    by_contra! h
    have hp := hm.two_le
    obtain rfl : m = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) hm
  exact ⟨fun ⟨hl,h,h',hp⟩ => ⟨hp,by omega,by omega,hl,h⟩,
    fun ⟨hp,h₃,h₂,hl,h⟩ => ⟨hl,h,he h h₂ h₃,hp⟩⟩

theorem drop_two (hp : 0 < p) (D : Finset ℕ) (hd : D.card ≤ 2) (L : ℕ) :
    Chebyshev.theta L ≤ log (6*(p:ℝ))+2*log L+
      log ((↑(∏ m ∈ pool p L \ D, m):ℝ)) := by
  let s := pool p L
  let r := s ∩ D
  let u := s \ D
  have he : s \ r = u := by ext n; simp [r,u]
  have h₀ : (∑ m ∈ r, log (m:ℝ)) ≤ 2 * log L := by
    have hb (m) (hm : m ∈ r) : log (m:ℝ) ≤ log L := by
      have h := pool_spec.mp (mem_inter.mp hm).1
      exact log_le_log (by exact_mod_cast h.2.1.pos) (by exact_mod_cast h.1)
    refine (sum_le_sum hb).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hh : r.card ≤ 2 := (card_le_card inter_subset_right).trans hd
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (log_natCast_nonneg L)
  have h₁ := omit_log (Nat.primesLE L) 2
  have h₂ := omit_log ((Nat.primesLE L).erase 2) 3
  have h₃ := omit_log (((Nat.primesLE L).erase 2).erase 3) p
  rw [← omitted_pool] at h₃
  have hsum := sum_sdiff (f:=fun m : ℕ => log (m:ℝ)) (show r ⊆ s from inter_subset_left)
  rw [he] at hsum
  have hm (m) (h : m ∈ u) : (m:ℝ) ≠ 0 := by
    exact_mod_cast (pool_spec.mp (mem_sdiff.mp h).1).2.1.ne_zero
  rw [prime_log_eq,Nat.cast_prod,log_prod hm,show (6:ℝ) = 2*3 by norm_num,
    log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by norm_num)]
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  unfold u s at *
  linarith only [h₀,h₁,h₂,h₃,hsum]

end BoundaryDomains.Phase
