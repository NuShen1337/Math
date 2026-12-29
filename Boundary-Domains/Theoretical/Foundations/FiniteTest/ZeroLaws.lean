import Statement.Foundations.FiniteTest.MatrixSyntax

/-! # Finite conjunctions and disjunctions of real polynomial equations -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {a b : Term} {x : Assignment}

theorem num_value (x : Assignment) (n : ℕ) (f : ℕ → Term) :
    (Term.total n f).evaluate x = ∑ i : Fin n, (f i.val).evaluate x := by
  induction n with
  | zero => simp [Term.total,Term.evaluate]
  | succ n ih =>
    rw [Term.total,Term.evaluate,ih,Fin.sum_univ_castSucc]
    rfl

theorem any_value (x : Assignment) (n : ℕ) (f : ℕ → Term) :
    (Term.any n f).evaluate x = ∏ i : Fin n, (f i.val).evaluate x := by
  induction n with
  | zero => simp [Term.any,Term.evaluate]
  | succ n ih =>
    rw [Term.any,Term.evaluate,ih,Fin.prod_univ_castSucc]
    rfl

theorem any_zero (x : Assignment) (n : ℕ) (f : ℕ → Term) :
    (Term.any n f).evaluate x = 0 ↔ ∃ i : Fin n, (f i.val).evaluate x = 0 := by
  simp only [any_value,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and]

theorem neg_value (x : Assignment) (a : Term) :
    a.neg.evaluate x = -a.evaluate x := by
  simp [Term.neg,Term.evaluate]

theorem sq_value (x : Assignment) (a : Term) :
    a.sq.evaluate x = (a.evaluate x)^2 := by
  rw [Term.sq,Term.evaluate,sq]

theorem gap_value (x : Assignment) (a b : Term) :
    (a.gap b).evaluate x = (a.evaluate x - b.evaluate x)^2 := by
  rw [Term.gap,sq_value,Term.evaluate,neg_value,sub_eq_add_neg]

theorem gap_zero (x : Assignment) (a b : Term) :
    0 ≤ (a.gap b).evaluate x ∧
    ((a.gap b).evaluate x = 0 ↔ a.evaluate x = b.evaluate x) := by
  rw [gap_value]
  exact ⟨sq_nonneg _,by rw [sq_eq_zero_iff,sub_eq_zero]⟩

theorem plus_zero
    (ha : 0 ≤ a.evaluate x)
    (hb : 0 ≤ b.evaluate x) :
    0 ≤ (a.plus b).evaluate x ∧
      ((a.plus b).evaluate x = 0 ↔ a.evaluate x = 0 ∧ b.evaluate x = 0) := by
  rw [Term.evaluate]
  exact ⟨add_nonneg ha hb,add_eq_zero_iff_of_nonneg ha hb⟩

theorem total_zero {f : ℕ → Term} {P : Fin n → Prop}
    (h : ∀ i : Fin n, 0 ≤ (f i.val).evaluate x ∧ ((f i.val).evaluate x = 0 ↔ P i)) :
    0 ≤ (Term.total n f).evaluate x ∧ ((Term.total n f).evaluate x = 0 ↔ ∀ i, P i) := by
  rw [num_value]
  have hn := fun (i : Fin n) (_ : i ∈ Finset.univ) => (h i).1
  refine ⟨Finset.sum_nonneg hn,?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  exact ⟨fun ht i => (h i).2.mp (ht i (Finset.mem_univ _)),fun ht i _ => (h i).2.mpr (ht i)⟩

end BoundaryDomains.FiniteTest
