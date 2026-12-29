import Theoretical.Inverse.Divisors.ResidueOrder
import Theoretical.Inverse.Divisors.SmallChoice

/-! # Only one large prime can occur as the exceptional prime of the residue order -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset
open scoped Classical

variable {p m n k q l r s a b i : ℕ}

theorem exceptional_lt [Fact p.Prime] (hm : m.Prime) (h₀ : 5 ≤ m)
    (hn : n.Prime) (h₁ : n ≠ p) (hmn : m ≠ n)
    (h : m ∣ period p l) (h' : period p l ∣ period p n * (6*n)) :
    m < n := by
  have hc : Nat.Coprime p n := (Nat.coprime_primes (Fact.out (p := p.Prime)) hn).mpr h₁.symm
  have hd : m ∣ period p n := by
    rcases hm.dvd_mul.mp (h.trans h') with he|he
    · exact he
    exact False.elim ((prime_away_six hm h₀)
      (((Nat.coprime_primes hm hn).mpr hmn).dvd_of_dvd_mul_right he))
  have hu := hd.trans (period_totient hc)
  rw [Nat.totient_prime hn] at hu
  have := hn.two_le
  have := Nat.le_of_dvd (by omega : 0 < n-1) hu
  omega

theorem exceptional_unique [Fact p.Prime] (hm : m.Prime) (h₀ : 5 ≤ m) (h₁ : m ≠ p)
    (hn : n.Prime) (g₀ : 5 ≤ n) (g₁ : n ≠ p)
    (h : period (size p m) l ∣ 6*m) (h' : ¬ period (size p m) l ∣ 6)
    (g : period (size p n) l ∣ 6*n) (g' : ¬ period (size p n) l ∣ 6) :
    m = n := by
  obtain ⟨ha,hb⟩ := exceptional_factor hm h h'
  obtain ⟨ga,gb⟩ := exceptional_factor hn g g'
  by_contra hmn
  exact (exceptional_lt hm h₀ hn g₁ hmn ha gb).not_ge
    (exceptional_lt hn g₀ hm h₁ (Ne.symm hmn) ga hb).le

theorem omit_one (p l : ℕ) [Fact p.Prime] :
    ∃ b : ℕ, ∀ m : ℕ, m.Prime → 5 ≤ m → m ≠ p → m ≠ b →
      period (size p m) l ∣ 6*m → period (size p m) l ∣ 6 := by
  by_cases h : ∃ m : ℕ, m.Prime ∧ 5 ≤ m ∧ m ≠ p ∧
      period (size p m) l ∣ 6*m ∧ ¬ period (size p m) l ∣ 6
  · obtain ⟨b,hb,h₀,h₁,h₂,h₃⟩ := h
    refine ⟨b,fun m hm g₀ g₁ he h' => ?_⟩
    by_contra hh
    exact he (exceptional_unique hm g₀ g₁ hb h₀ h₁ h' hh h₂ h₃)
  · refine ⟨0,fun m hm g₀ g₁ _ h' => ?_⟩
    by_contra hh
    exact h ⟨m,hm,g₀,g₁,h',hh⟩

end BoundaryDomains.Phase
