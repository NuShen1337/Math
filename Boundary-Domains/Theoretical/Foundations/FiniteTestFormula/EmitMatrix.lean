import Theoretical.Foundations.FiniteTestFormula.ArrayEmit

/-! # Printing the matrix equalities and norm inequalities -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

variable {U V : A → ArrayExpr}

theorem ArrayPrint.equalities (d : ℕ) (hu : ArrayPrint S U) (hv : ArrayPrint S V) :
    Writes S (fun a => entries d (U a) (V a)) := by
  unfold entries
  apply Writes.fixed
  intro i
  apply Writes.fixed
  intro j
  exact ((hu i j).1.gap (hv i j).1).plus ((hu i j).2.gap (hv i j).2)

theorem ArrayPrint.imaginary (d : ℕ) (hu : ArrayPrint S U) :
    Writes S (fun a => imag d (U a)) := by
  unfold imag
  apply Writes.fixed
  intro i
  apply Writes.fixed
  intro j
  exact (hu i j).2.square

theorem ArrayPrint.window (d : ℕ) (ε : ℚ) (hu : ArrayPrint S U) (hv : ArrayPrint S V) :
    Writes S (fun a => normTest d ε (U a) (V a)) :=
  ((hu.adjoint.mul d hu).add (hv.adjoint.mul d hv)).equalities d (.const (target ε))

end BoundaryDomains.Bounded
