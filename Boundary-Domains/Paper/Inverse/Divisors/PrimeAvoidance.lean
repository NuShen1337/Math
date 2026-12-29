import Theoretical.Inverse.Divisors.ExceptionalPrime
import Theoretical.Inverse.Divisors.PrimeLossCase

/-! # At most two prime periods have to be omitted for any given divisor -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset
open scoped Classical

variable {p m n k q l r s a b i : ℕ}

theorem prime_avoidance (p : ℕ) [Fact p.Prime] (hl : l.Prime) :
    ∃ D : Finset ℕ, D.card ≤ 2 ∧
      ∀ m : ℕ, m.Prime → 5 ≤ m → m ≠ p → m ∉ D →
        ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧ ¬ l ∣ planeOrder p m k := by
  obtain ⟨b,hb⟩ := omit_one p l
  refine ⟨{l,b},(card_insert_le _ _).trans (by simp),?_⟩
  intro m hm h₀ hp hd
  simp only [mem_insert,mem_singleton,not_or] at hd
  exact avoids_nonexceptional hl hm hp (Ne.symm hd.1) (hb m hm h₀ hp hd.2)

end BoundaryDomains.Phase
