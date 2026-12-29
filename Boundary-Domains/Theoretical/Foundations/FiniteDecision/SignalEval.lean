import Statement.Foundations.FiniteDecision.InvPresentation

/-! # The exact equations tested by the presentation -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open RankRing

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

theorem ring_eval (X : Table V d) (f : Expr V) :
    ringValue (algebraMap ℂ _) X f = eval X f := by
  induction f with
  | var i => rfl
  | const q => exact Algebra.algebraMap_eq_smul_one _
  | add f g hf hg => rw [ringValue,eval,hf,hg]
  | mul f g hf hg => rw [ringValue,eval,hf,hg]
  | adj f hf => rw [ringValue,eval,hf,Matrix.star_eq_conjTranspose]

theorem difference_zero (X : V → R) (a b : Expr V) :
    ringValue (algebraMap ℂ _) X (difference a b) = 0 ↔
      ringValue (algebraMap ℂ _) X a = ringValue (algebraMap ℂ _) X b := by
  rw [difference,ringValue,ringValue,ringValue,Rat.cast_neg,Rat.cast_one,map_neg,map_one,
    neg_one_mul,← sub_eq_add_neg,sub_eq_zero]

theorem read_signal (X : V → R) (i : V) :
    ringValue (algebraMap ℂ _) X (signal i) = affine (X i) (star (X i)) := by
  simp only [signal,ringValue,affine,Rat.cast_div,Rat.cast_ofNat]

theorem read_clause (X : Option V → R) (a : Clause V) :
    ringValue (algebraMap ℂ _) X a.equation = 0 ↔
      a.holds (fun i => affine (X (some i)) (star (X (some i)))) := by
  cases a with
  | one i => rw [Clause.equation,difference_zero,read_signal,ringValue,Rat.cast_one,map_one];rfl
  | plus i j k => rw [Clause.equation,difference_zero,ringValue,read_signal,read_signal,read_signal];rfl
  | inv i j =>
    rw [Clause.equation,difference_zero,ringValue,ringValue,read_signal,read_signal,Rat.cast_one,map_one]
    rfl

theorem read_all (q : J → Clause V) (X : Option V → R) :
    (∀ j, ringValue (algebraMap ℂ _) X (presentation q j) = 0) ↔
      (∀ i j, Commute (X i) (X j)) ∧ affine (X none) (star (X none)) = 1 ∧
      ∀ j, (q j).holds (fun i => affine (X (some i)) (star (X (some i)))) := by
  constructor
  · intro h
    refine ⟨fun i j => ?_,?_,fun j => (read_clause X (q j)).mp (h (.inr (some j)))⟩
    · exact (difference_zero X _ _).mp (h (.inl (i,j)))
    · have hu := h (.inr none)
      rwa [presentation,difference_zero,read_signal,ringValue,Rat.cast_one,map_one] at hu
  · rintro ⟨hc,hd,hs⟩ (⟨i,j⟩|(_|j))
    · rw [presentation,difference_zero];exact hc i j
    · rw [presentation,difference_zero,read_signal,ringValue,Rat.cast_one,map_one,hd]
    · exact (read_clause X _).mpr (hs j)

end BoundaryDomains.FiniteTest
