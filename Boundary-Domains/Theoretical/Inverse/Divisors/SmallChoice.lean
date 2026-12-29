import Theoretical.Inverse.Grassmann.GrassBounds

/-! # Selecting a subspace dimension when the residue order divides six -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset
open scoped Classical

variable {p m n k q l r s a b i : ℕ}

theorem indices_six (h : k ∣ 6) : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6 := by
  have hk := Nat.le_of_dvd (by decide : 0 < 6) h
  interval_cases k <;> first | decide | contradiction

theorem prime_away_six (hl : l.Prime) (h : 5 ≤ l) : ¬ l ∣ 6 := by
  intro he
  rcases hl.dvd_mul.mp (show l ∣ 2*3 from he) with hd|hd
  · have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega

theorem small_step (hl : l.Prime) (hlt : l < 5) (hs : s ∣ l-1) :
    s*l ∣ 6 ∧ ¬ l^2 ∣ 6 := by
  have h₀ := hl.two_le
  have hh := Nat.le_of_dvd (by omega : 0 < l-1) hs
  interval_cases l <;> interval_cases s <;> first | decide | contradiction

theorem choose_step (hl : l.Prime) (hm : m.Prime) (he : l ≠ m)
    (hs : s ∣ 6) (hs' : s ∣ l-1) :
    ∃ k : ℕ, k ∣ 6 ∧ (k = s ∨ k = s*l) ∧ ¬ l ∣ (6*m)/k := by
  have hc := (Nat.coprime_primes hl hm).mpr he
  by_cases hh : 5 ≤ l
  · refine ⟨s,hs,Or.inl rfl,fun h => ?_⟩
    have hd : l ∣ 6*m := h.trans (Nat.div_dvd_of_dvd (dvd_mul_of_dvd_left hs m))
    exact prime_away_six hl hh (hc.dvd_of_dvd_mul_right hd)
  · obtain ⟨hk,hk'⟩ := small_step hl (lt_of_not_ge hh) hs'
    refine ⟨s*l,hk,Or.inr rfl,fun h => ?_⟩
    have hd := (Nat.dvd_div_iff_mul_dvd (dvd_mul_of_dvd_left hk m)).mp h
    have hx : l^2 ∣ 6*m := dvd_trans (by rw [sq,mul_assoc]; exact dvd_mul_left _ _) hd
    exact hk' ((hc.pow_left 2).dvd_of_dvd_mul_right hx)

end BoundaryDomains.Phase
