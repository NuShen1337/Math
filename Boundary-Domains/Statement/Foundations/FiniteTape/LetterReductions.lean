import Statement.Foundations.FiniteDecision.Problems

/-! # Polynomial time reductions with an explicitly finite alphabet on every stack -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2 Finset FiniteTest
open scoped Classical

variable {K Λ σ : Type} {Γ : K → Type} {s : Finset (Σ k, Γ k)} {k : K}
variable {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}

def Step (P Q : Problem) : Prop :=
  Function.Injective P.write ∧ Function.Injective Q.write ∧
  ∃ g : P.Input → Q.Input, (∃ M : TM2ComputableInPolyTime P.write Q.write g,
    ∀ i, Finite (M.tm.Γ i)) ∧ ∀ p, P.yes p ↔ Q.yes (g p)

def ReducesWithFiniteStacks (P Q : Problem) : Prop :=
  Relation.ReflTransGen Step P Q

end BoundaryDomains.FiniteTape
