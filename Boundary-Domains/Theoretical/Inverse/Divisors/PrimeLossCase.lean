import Theoretical.Inverse.Divisors.ResidueOrder
import Theoretical.Inverse.Divisors.AdjustedFactor
import Theoretical.Inverse.Divisors.SmallChoice

/-! # A nonzero subspace count for every nonexceptional period -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset
open scoped Classical

variable {p m n k q l r s a b i : ℕ}

variable [Fact p.Prime]

theorem line_nondvd (hc : Nat.Coprime p m) (hm : 0 < m)
    (hh : ¬ l ∣ size p m ^ (6*m)-1) : ¬ l ∣ planeOrder p m 1 := by
  rw [line_order hc hm] at hh
  exact fun h => hh (dvd_mul_of_dvd_left h _)

theorem avoids_characteristic (hc : Nat.Coprime p m) (hm : 0 < m) :
    ¬ p ∣ planeOrder p m 1 := by
  exact line_nondvd hc hm (absent_residue (Fact.out (p := p.Prime) : p.Prime).one_lt
    (period_pos hc hm) (by omega))

theorem avoids_short_order (hl : l.Prime) (hm : m.Prime)
    (hc : Nat.Coprime p m) (h₁ : Nat.Coprime p l) (he : l ≠ m)
    (hs : period (size p m) l ∣ 6) :
    ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧ ¬ l ∣ planeOrder p m k := by
  obtain ⟨k,hk,hk',h₀⟩ := choose_step hl hm he hs (order_divides hl h₁)
  have hn : k ∣ 6*m := dvd_mul_of_dvd_left hk m
  have hp := Nat.mul_pos (by decide : 0 < 6) hm.pos
  have hi := Nat.le_of_dvd hp hn
  exact ⟨k,indices_six hk,adjusted_test hl (size_gt_one hc hm.pos)
    (Nat.pos_of_dvd_of_pos hs (by decide)) (Nat.pos_of_dvd_of_pos hn hp)
    hk' hn h₀ hi (short_factors hc hm.pos hi)⟩

theorem avoids_nonexceptional (hl : l.Prime) (hm : m.Prime) (hp : m ≠ p)
    (he : l ≠ m) (hs : period (size p m) l ∣ 6*m → period (size p m) l ∣ 6) :
    ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧ ¬ l ∣ planeOrder p m k := by
  have hp' : p.Prime := Fact.out
  have hc := (Nat.coprime_primes hp' hm).mpr hp.symm
  by_cases h : p = l
  · subst l
    exact ⟨1,Or.inl rfl,avoids_characteristic hc hm.pos⟩
  by_cases hu : period (size p m) l ∣ 6*m
  · exact avoids_short_order hl hm hc ((Nat.coprime_primes hp' hl).mpr h) he (hs hu)
  exact ⟨1,Or.inl rfl,line_nondvd hc hm.pos
    (fun he' => hu ((residue_iff (size_gt_one hc hm.pos) l _).mp he'))⟩

end BoundaryDomains.Phase
