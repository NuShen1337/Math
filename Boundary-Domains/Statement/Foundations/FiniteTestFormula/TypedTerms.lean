import Statement.Foundations.FiniteTestFormula.NumberReader
import Statement.Foundations.FiniteTestLoops.LoopWord

/-! # Printing a polynomial, an entry or a matrix of expressions -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

def Writes (S : Frame A) (r : A → Term) : Prop :=
  Emit S (fun a => expressionCode (r a))

def Components (S : Frame A) (r : A → Parts) : Prop :=
  Writes S (fun a => (r a).1) ∧ Writes S (fun a => (r a).2)

def ArrayPrint (S : Frame A) (r : A → ArrayExpr) : Prop :=
  ∀ i j, Components S (fun a => r a i j)

end BoundaryDomains.Bounded
