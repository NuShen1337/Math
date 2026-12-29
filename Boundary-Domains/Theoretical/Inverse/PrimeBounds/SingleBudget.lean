import Theoretical.Inverse.PrimeBounds.OmitCharacteristic

/-! # The factor twenty-four for the short-period dimension -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem single_budget [Fact p.Prime] (L : ℕ)
    (h : (L.primeCounting:ℝ) ≤ 4*L/log L) :
    log ((↑(∏ m ∈ (Nat.primesLE L).erase p,phaseOrder p m) : ℝ)) ≤
        24 * log p * (L:ℝ)^3 / log L := by
  let s := (Nat.primesLE L).erase p
  have hr (m : ℕ) (hm : m ∈ s) :=
    prime_period_bound (Nat.mem_primesLE.mp (mem_erase.mp hm).2).2 (mem_erase.mp hm).1
  have hn (m : ℕ) (hm : m ∈ s) : (phaseOrder p m:ℝ) ≠ 0 := by
    exact_mod_cast (hr m hm).1.ne'
  have hp := log_natCast_nonneg p
  have he (m : ℕ) (hm : m ∈ s) :
      log (phaseOrder p m:ℝ) ≤ 6 * (L:ℝ)^2 * log p := by
    have hx := (Nat.mem_primesLE.mp (mem_erase.mp hm).2).1
    have hy := (hr m hm).2.1.trans ((Nat.sub_le _ _).trans hx)
    refine (hr m hm).2.2.trans (mul_le_mul_of_nonneg_right ?_ hp)
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hx hy) (by norm_num)
  rw [Nat.cast_prod,log_prod hn]
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : s.card ≤ L.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (erase_subset _ _)
  refine (mul_le_mul_of_nonneg_right
    ((show (s.card:ℝ) ≤ L.primeCounting by exact_mod_cast hc).trans h)
    (by positivity : (0:ℝ) ≤ 6 * (L:ℝ)^2 * log p)).trans_eq ?_
  ring

end BoundaryDomains.Phase
