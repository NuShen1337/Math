import Theoretical.Inverse.CounterPath.StateInit
import Theoretical.Inverse.Counter.LocalRows

/-! # The enabled instruction has gate one and all other gates vanish -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

omit [StarRing R] in
theorem gate_exact (b c : Bool) :
    (if b then scalar (R:=R) (lamp c) else 1-scalar (lamp c))=if b=c then 1 else 0 := by
  cases b <;> cases c <;>
    simp [lamp,scalar_one,scalar_zero]

variable [DecidableEq Q] [DecidableEq K] (C : Machine Q K) (f : ℕ → V → R)

theorem selectors_exact (t : ℕ) (b : Q × Bool) :
    value (combine (follow C f t) (follow C f (t+1))) (selector C b) =
      if b=C.line t then 1 else 0 := by
  rcases b with ⟨q,z⟩
  rw [value_selector]
  simp only [follow,flag,register,implement,stateValue,gate_exact,Machine.line,Machine.active,
    Prod.mk.injEq]
  by_cases he : q=(C.state t).1
  · subst q
    simp only [↓reduceIte,scalar_one,one_mul,true_and]
  · simp only [he,↓reduceIte,scalar_zero,zero_mul,false_and]

theorem check_exact (t : ℕ) (a : Bool × K) :
    value (combine (follow C f t) (follow C f (t+1))) (checkBit a)=0 := by
  rcases a with ⟨_|_,i⟩
  · rw [value_first_bit]; exact flag_real _
  · rw [value_second_bit]; exact flag_aux _

end BoundaryDomains.Controller
