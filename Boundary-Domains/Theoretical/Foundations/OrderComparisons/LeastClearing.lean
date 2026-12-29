import Theoretical.Foundations.RankObstruction.Integral
import Statement.Foundations.Experiments.Resources

/-! # Divisibility by the first positive clearing integer -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem cleared_multiple {a b : ℕ} (hab : a ∣ b)
    (ha : ∀ i j, ∃ c : ℤ, (a:ℂ) * P i j = (c:ℂ)) :
    ∀ i j, ∃ c : ℤ, (b:ℂ) * P i j = (c:ℂ) := by
  obtain ⟨r,rfl⟩ := hab
  intro i j
  obtain ⟨c,hc⟩ := ha i j
  refine ⟨r*c,?_⟩
  rw [mul_comm a, Nat.cast_mul,mul_assoc,hc]
  push_cast
  rfl

theorem cleared_residue {a b : ℕ}
    (ha : ∀ i j, ∃ c : ℤ, (a:ℂ) * P i j = (c:ℂ))
    (hb : ∀ i j, ∃ c : ℤ, (b:ℂ) * P i j = (c:ℂ)) :
    ∀ i j, ∃ c : ℤ, ((b%a:ℕ):ℂ) * P i j = (c:ℂ) := by
  intro i j
  obtain ⟨c,hc⟩ := hb i j
  obtain ⟨e,he⟩ := cleared_multiple (dvd_mul_right a (b/a)) ha i j
  refine ⟨c-e,?_⟩
  rw [Nat.mod_eq_sub_mul_div, Nat.cast_sub (Nat.mul_div_le _ _),sub_mul,hc,he,Int.cast_sub]

theorem least_clearing_dvd {a b : ℕ}
    (ha : IsLeast {n : ℕ | 0 < n ∧ ∀ i j, ∃ c : ℤ, (n:ℂ)*P i j = (c:ℂ)} a)
    (hb : ∀ i j, ∃ c : ℤ, (b:ℂ)*P i j = (c:ℂ)) : a ∣ b := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra he
  exact (Nat.mod_lt b ha.1.1).not_ge
    (ha.2 ⟨Nat.pos_of_ne_zero he,cleared_residue ha.1.2 hb⟩)

end BoundaryDomains.OrderAudit
