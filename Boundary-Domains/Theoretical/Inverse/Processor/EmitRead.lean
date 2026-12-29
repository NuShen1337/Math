import Statement.Inverse.Processor.RunTerms
import Theoretical.Inverse.Counter.LocalRows

/-! # Evaluation of the five types of local constraints -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable [Algebra ℂ R] (o : Op V) (g h : Bus V → R)

theorem eval_formula (e : Expr (Cell V)) :
    value (combine g h) (formula e) = value (dataAt g) e := by
  rw [formula,value_rename]
  rfl

theorem eval_core (i : Core) :
    value (combine g h) (rules o (.inl i)) = defectAt (core (dataAt g)) i := by
  cases i with
  | none => rw [rules,value_sub]; rfl
  | some i => rw [rules,value_sub,value_one]; rfl

theorem eval_init (i : V) (he : o.begins=true) :
    value (combine g h) (rules o (.inr (.inl i))) =
      g (some (.inr i)) - scalar (o.seed i) := by
  simp only [rules,he,↓reduceIte,value_sub]
  rfl

theorem eval_move (i : Cell V) (he : o.ends=false) :
    value (combine g h) (rules o (.inr (.inr (.inl i)))) =
      h (some i) - value (dataAt g) (o.change i) := by
  simp only [rules,he,Bool.false_eq_true,↓reduceIte,value_sub,eval_formula]
  rfl

theorem eval_test :
    value (combine g h) (rules o (.inr (.inr (.inr false)))) = value (dataAt g) o.test :=
  eval_formula _ _ _

theorem eval_reward :
    value (combine g h) (rules o (.inr (.inr (.inr true)))) =
      g none - value (dataAt g) o.give := by
  rw [rules,value_sub,eval_formula]
  rfl

end BoundaryDomains.Controller
