import Theoretical.Inverse.Divisors.GeometricUnit

/-! # Comparing the two residue orders without a choice of generators -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset
open scoped Classical

variable {p m n k q l r s a b i : ℕ}

theorem order_factor (p m l : ℕ) : period (size p m) l ∣ period p l := by
  rw [period,size,Nat.cast_pow]
  exact orderOf_pow_dvd _

theorem order_lift (p m l : ℕ) :
    period p l ∣ period p m * period (size p m) l := by
  rw [period,orderOf_dvd_iff_pow_eq_one,pow_mul]
  rw [show (p : ZMod l) ^ period p m = ((size p m : ℕ) : ZMod l) by rw [size,Nat.cast_pow]]
  exact pow_orderOf_eq_one _

theorem exceptional_factor (hm : m.Prime) (hs : period (size p m) l ∣ 6*m)
    (hh : ¬ period (size p m) l ∣ 6) :
    m ∣ period p l ∧ period p l ∣ period p m * (6*m) := by
  refine ⟨?_,(order_lift p m l).trans (Nat.mul_dvd_mul_left _ hs)⟩
  apply dvd_trans _ (order_factor p m l)
  by_contra hn
  exact hh ((hm.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hs)

theorem order_divides (hl : l.Prime) (hc : Nat.Coprime p l) :
    period (size p m) l ∣ l-1 := by
  rw [← Nat.totient_prime hl]
  exact (order_factor p m l).trans (period_totient hc)

theorem absent_residue (hp : 1 < p) (hr : 0 < r) (hn : 0 < n) :
    ¬ p ∣ (p^r)^n - 1 := by
  have he : p ∣ (p^r)^n := dvd_trans (dvd_pow_self p hr.ne') (dvd_pow_self _ hn.ne')
  rw [Nat.dvd_sub_iff_right (pow_pos (pow_pos (Nat.zero_lt_of_lt hp) r) n) he]
  exact fun h => hp.not_ge (Nat.le_of_dvd one_pos h)

end BoundaryDomains.Phase
