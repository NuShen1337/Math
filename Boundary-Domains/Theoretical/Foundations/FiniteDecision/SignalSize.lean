import Theoretical.Foundations.FiniteDecision.ListCost
import Mathlib.Tactic.NormNum.GCD

/-! # The bounded equation templates have uniform cost -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem bounded_list (L : List (ℚ × ℕ)) (hn : L.length ≤ 10) (hl : (L.map Prod.snd).sum ≤ 20)
    (hw : (L.map fun a => (((((L.map (fun b => b.1.den)).prod) / a.1.den : ℕ) : ℤ) *
      a.1.num).natAbs).sum ≤ 2^56) :
    listCost L ≤ 1200 := by
  have h := Nat.mul_le_mul (Nat.clog_le_of_le_pow hw) hn
  unfold listCost
  dsimp only
  omega

theorem template_bound (q : J → Clause V) (a : Test V J) :
    equationCost (presentation q a) ≤ 1200 := by
  rw [cost_lengths]
  rcases a with ⟨i,j⟩ | (_|j)
  case' inr.some => rw [presentation];cases q j
  all_goals
    simp [lengths,signal,presentation,difference,Clause.equation,expand,times,turn]
    apply bounded_list <;> norm_num

theorem presentation_budget [Fintype J] [Fintype V] (q : J → Clause V) :
    budget (presentation q) ≤ costBound (Fintype.card V) (Fintype.card J) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => template_bound q a
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  simp only [Test,Fintype.card_sum,Fintype.card_prod,Fintype.card_option] at h
  exact Nat.add_le_add_left (h.trans_eq (Nat.mul_comm _ _)) 1

end BoundaryDomains.FiniteTest
