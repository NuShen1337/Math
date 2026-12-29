import Theoretical.Inverse.PrimeBounds.SingleBudget
import Paper.Inverse.Phases.SinglePhase

/-! # Every sufficiently large cutoff gives the printed order estimate -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem cutoff_product (p : ℕ) [Fact p.Prime] :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, 0 < t →
      log (10*Real.pi/t) + log p ≤ (L:ℝ)/2 →
      let s := (Nat.primesLE L).erase p
      let M := ∏ m ∈ s,m
      let d := ∏ m ∈ s,phaseOrder p m
      available p M d ∧ 10*Real.pi/(M:ℝ) ≤ t ∧
        log (d:ℝ) ≤ 24 * log p * (L:ℝ)^3 / log L := by
  filter_upwards [theta_half,count_four] with L hL h₄
  intro t ht hr s M d
  have he (m : ℕ) (hm : m ∈ s) : m.Prime ∧ m ≠ p :=
    ⟨(Nat.mem_primesLE.mp (mem_erase.mp hm).2).2,(mem_erase.mp hm).1⟩
  have hp : (0:ℝ) < M := by
    exact_mod_cast (prod_pos fun m hm => (he m hm).1.pos : 0 < M)
  refine ⟨prime_product s he,?_,single_budget L h₄⟩
  rw [div_le_iff₀ hp,mul_comm t,← div_le_iff₀ ht,← log_le_log_iff (by positivity) hp]
  have hdrop : Chebyshev.theta L ≤ log p + log (M:ℝ) := erase_characteristic p L
  linarith

theorem first_power (a : ℝ) (ha : 1 < a) :
    ∃ j : ℕ, a ≤ (2:ℝ)^j ∧ (2:ℝ)^j < 2*a ∧ ∀ i < j, (2:ℝ)^i < a := by
  have h : ∃ j : ℕ, a ≤ (2:ℝ)^j :=
    (pow_unbounded_of_one_lt a (by norm_num : (1:ℝ)<2)).imp fun _ h => h.le
  refine ⟨Nat.find h,Nat.find_spec h,?_,fun i hi => lt_of_not_ge (Nat.find_min h hi)⟩
  have hp : 0 < Nat.find h := by
    by_contra! hz
    have hh := Nat.find_spec h
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hh
    linarith
  have hx := lt_of_not_ge (Nat.find_min h (Nat.sub_lt hp Nat.one_pos))
  rw [← Nat.sub_add_cancel hp,pow_succ]
  linarith

end BoundaryDomains.Phase
