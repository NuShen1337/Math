import Statement.Inverse.PhaseRates.RateData

/-! # The prime pool retains a large product after two further omissions -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

theorem pool_spec {p n m : ℕ} :
    m ∈ pool p n ↔ m ≤ n ∧ m.Prime ∧ 5 ≤ m ∧ m ≠ p := by
  simp [pool,Nat.mem_primesLE,and_assoc]

theorem pool_coprime [Fact p.Prime] (h : m ∈ pool p n) : Nat.Coprime p m := by
  obtain ⟨_,hp,_,he⟩ := pool_spec.mp h
  exact (Nat.coprime_primes (Fact.out (p := p.Prime)) hp).mpr he.symm

theorem lost_count (p n : ℕ) (D : Finset ℕ) (hd : D.card ≤ 2) :
    ((Nat.primesLE n) \ (pool p n \ D)).card ≤ 8 := by
  have he : Nat.primesLE n \ (pool p n \ D) ⊆ insert p (Finset.range 5 ∪ D) := by
    intro m hm
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
    by_contra hh
    simp only [mem_insert,mem_union,mem_range,not_or,not_lt] at hh
    exact h₂ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h₁,hh.2.1,hh.1⟩,hh.2.2⟩)
  refine (card_le_card he).trans ((card_insert_le _ _).trans ?_)
  have h := card_union_le (Finset.range 5) D
  rw [card_range] at h
  omega

theorem log_remaining (p n : ℕ) (hn : 0 < n) (D : Finset ℕ) (hd : D.card ≤ 2) :
    (∑ m ∈ Nat.primesLE n, log m) ≤
      8 * log (n:ℝ) + log ((↑(∏ m ∈ pool p n \ D, m) : ℝ)) := by
  let s := pool p n \ D
  let r := Nat.primesLE n \ s
  have hu : s ⊆ Nat.primesLE n := fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).1
  have he : ∑ m ∈ r, log (m:ℝ) ≤ 8*log n := by
    have h₁ : ∀ m ∈ r, log (m:ℝ) ≤ log n := by
      intro m hm
      obtain ⟨h₀,hp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hm).1
      exact log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h₀)
    refine (sum_le_sum h₁).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast lost_count p n D hd)
      (log_nonneg (by exact_mod_cast hn))
  have hh : ∀ m ∈ s, (m:ℝ) ≠ 0 := fun m hm => by
    exact_mod_cast (Nat.mem_primesLE.mp (hu hm)).2.ne_zero
  rw [Nat.cast_prod,Real.log_prod hh,← sum_sdiff hu]
  exact add_le_add he le_rfl

end BoundaryDomains.Phase
