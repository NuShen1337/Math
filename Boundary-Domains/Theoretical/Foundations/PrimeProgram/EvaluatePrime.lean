import Theoretical.Foundations.PrimeProgram.SharedPrimeKeys
import Theoretical.Inverse.Switches.CircularRoot

/-! # Evaluation of the literal program on any feasible unitary tuple -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

variable {X : BoundaryDomains.Table (PrimeKey p) d}

theorem prime_item_val (h : Feasible .complex X) (i : Fin 3) (g : LocalTable p) :
    eval X (primeItem i g) = (primeRead h i g).val := by
  by_cases he : g = 1
  · simp [he,primeItem,eval,prime_read_one]
  rw [primeItem,ite_eq_right he,primeRead,ite_eq_right he]
  rfl

theorem prime_letter_val (h : Feasible .complex X) (a : Symbol p) :
    eval X (primeLetter a) = (evaluate (fun i x => primeRead h i (left p x)) a).val := by
  unfold primeLetter evaluate
  by_cases hb : a.2
  · simp only [ite_eq_left hb,eval,prime_item_val h]
    by_cases he : left p a.1.2 = 1
    · simp only [he,prime_read_one,Units.val_one,inv_one,conjTranspose_one]
    rw [primeRead,ite_eq_right he]
    rfl
  simp only [ite_eq_right hb,prime_item_val h]

theorem prime_word_val (h : Feasible .complex X) (w : List (Symbol p)) :
    eval X (primeProduct w) = (readWord (fun i x => primeRead h i (left p x)) w).val := by
  induction w with
  | nil => simp [primeProduct,eval,readWord]
  | cons a w ih =>
    rw [primeProduct,eval,prime_letter_val h,ih]
    simp only [readWord,List.map_cons,List.prod_cons,Units.val_mul]

theorem prime_multiplication (h : Feasible .complex X) (k : Fin (2*wordConstant 720))
    (i : Fin 3) (g l : LocalTable p) :
    eval X (primeList p (.inl (k,i,g,l))) =
      (primeRead h i g).val * (primeRead h i l).val - (primeRead h i (g*l)).val := by
  rw [primeList,eval_difference,eval,prime_item_val h,prime_item_val h,prime_item_val h]

theorem prime_word_test (h : Feasible .complex X) (j : Fin 2) :
    eval X (primeList p (.inr (.inl j))) = X none - primePhase (primeRead h) := by
  rw [primeList,eval_difference,prime_word_val h]
  rfl

theorem prime_quartic_test (X : BoundaryDomains.Table (PrimeKey p) d) :
    eval X (primeList p (.inr (.inr ()))) = quartic (X none) := by
  rw [primeList,eval_quartic]
  rfl

end BoundaryDomains.RootTable
