import Theoretical.Foundations.FiniteTestRational.ElementSplit

/-! # Counting one distinguished entry of a product -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem count_one [DecidableEq V] (x : V → ℝ) (s : Finset V) (k : ℕ) :
    (∑ j ∈ s, x j * elementary x (s.erase j) k) =
      (k+1:ℝ) * elementary x s (k+1) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have he : powersetCard (k+1) (∅ : Finset V) = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp [elementary,he]
  | @insert i s hi ih =>
    rw [sum_insert hi,erase_insert hi,elementary_insert x hi]
    cases k with
    | zero =>
      have h := ih 0
      simp only [elementary_zero,Nat.cast_zero,zero_add,one_mul,mul_one] at h ⊢
      rw [h,add_comm]
    | succ k =>
      have he (j : V) (hj : j ∈ s) :
          x j * elementary x ((insert i s).erase j) (k+1) =
            x j * elementary x (s.erase j) (k+1) + x i * (x j * elementary x (s.erase j) k) := by
        have hn : i ≠ j := by rintro rfl; exact hi hj
        rw [erase_insert_of_ne hn,elementary_insert x (fun a => hi (mem_of_mem_erase a))]
        ring
      rw [sum_congr rfl he,sum_add_distrib,← mul_sum,ih (k+1),ih k]
      push_cast
      ring

end BoundaryDomains.FiniteTest
