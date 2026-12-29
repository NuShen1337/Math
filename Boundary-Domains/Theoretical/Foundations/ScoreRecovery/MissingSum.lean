import Theoretical.Inverse.SharedScore.Dominance
import Theoretical.Inverse.SharedScore.GlobalCount

/-! # Controlling a single missing group of columns -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n : ℕ} {V J : Type} {F : Coeff} {z : ℝ}

variable [Fintype J] [Fintype V] {L : J → Row V}

theorem data_budget (r : J → ℕ) (d c : ℕ) (h : ∀ j, 11*r j ≤ d+c) :
    11 * ∑ i, r i ≤ Fintype.card J * (d+c) ∧
    ∀ j, 11 * (∑ i, r i) + d ≤ Fintype.card J * (d+c) + 11*r j := by
  have h₁ := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← Finset.mul_sum,Finset.sum_const,card_univ,smul_eq_mul] at h₁
  refine ⟨h₁,?_⟩
  intro j
  have h₂ (i : J) : 11*r i + (if i = j then d else 0) ≤
      (d+c) + (if i = j then 11*r j else 0) := by
    by_cases hi : i = j
    · subst i
      simp only [ite_true]
      omega
    · simpa only [ite_eq_right hi,add_zero] using h i
  have h₃ := sum_le_sum (s := univ) (fun i _ => h₂ i)
  simpa only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    smul_eq_mul,Nat.mul_add] using h₃

theorem positive_weight (J : Type) [Fintype J] :
    1 + 44*Fintype.card J*2^26 ≤ primaryWeight J := by
  rw [primaryWeight]
  linarith only [Nat.zero_le (Fintype.card J)]

end BoundaryDomains.Compiler
