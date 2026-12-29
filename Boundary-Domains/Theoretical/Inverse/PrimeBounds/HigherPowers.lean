import Theoretical.Inverse.PhaseRates.PrimeLog

/-! # A single logarithm for each prime with a higher power -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem higher_powers (n : ℕ) :
    Chebyshev.psi n - Chebyshev.theta n ≤ √(n:ℝ) * log n := by
  rw [Chebyshev.psi_eq_sum_mul_log_prime,prime_log_eq,← sum_sub_distrib]
  let U := (Nat.primesLE n).filter fun p => 2 ≤ Nat.log p n
  have hu : U ⊆ Icc 1 ⌊√(n:ℝ)⌋₊ := by
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    obtain ⟨h₀,hp⟩ := Nat.mem_primesLE.mp h
    have hh := Nat.pow_le_of_le_log (hp.pos.trans_le h₀).ne' he
    refine mem_Icc.mpr ⟨hp.pos,Nat.le_floor ?_⟩
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast hh
  have hc : (U.card:ℝ) ≤ √(n:ℝ) := by
    have hh := card_le_card hu
    rw [Nat.card_Icc] at hh
    simp only [Nat.add_sub_cancel] at hh
    exact (show (U.card:ℝ) ≤ ↑⌊√(n:ℝ)⌋₊ by exact_mod_cast hh).trans
      (Nat.floor_le (sqrt_nonneg _))
  let f : ℕ → ℝ := fun p => (Nat.log p n:ℝ)*log p-log p
  have he : ∑ p ∈ Nat.primesLE n, f p = ∑ p ∈ U, f p := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hn
    obtain ⟨hp₀,hp'⟩ := Nat.mem_primesLE.mp hp
    have hlo : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp'.one_lt (by simpa)
    have hup : ¬2 ≤ Nat.log p n := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    simp only [f,show Nat.log p n = 1 by omega,Nat.cast_one,one_mul,sub_self]
  rw [he]
  have hb (p) (hp : p ∈ U) : f p ≤ log n := by
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    have hp₀ := hp'.pos
    have h₁ := Nat.pow_log_le_self p (hp'.pos.trans_le h).ne'
    have ht := log_le_log (by positivity : (0:ℝ)<(p:ℝ)^(Nat.log p n))
      (show (p:ℝ)^(Nat.log p n) ≤ (n:ℝ) by exact_mod_cast h₁)
    rw [log_pow] at ht
    exact (sub_le_self _ (log_natCast_nonneg p)).trans ht
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (log_natCast_nonneg _)

theorem sharp_theta (n : ℕ) :
    (n:ℝ)*log 2-log (n+1)-√(n:ℝ)*log n ≤ Chebyshev.theta n := by
  linarith only [Chebyshev.psi_ge n,higher_powers n]

end BoundaryDomains.Phase
