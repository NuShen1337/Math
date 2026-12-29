import Statement.Foundations.FiniteTestLoops.LoopFrame

/-! # Realizing a binary output by its width and position test -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

def Emit (S : Frame A) (w : A → List Bool) : Prop :=
  Quick S (fun a => (w a).length) ∧
  Test (extend S) (fun x => (w x.1)[x.2]? = some true)

def Transduces (input : A → List Bool) (output : A → List Bool) : Prop :=
  ∃ P : Printer, ∃ p : Polynomial ℕ,
    (∀ w, P.work w ≤ p.eval w.length) ∧
    ∀ a, P.run (input a) = output a

end BoundaryDomains.Bounded
