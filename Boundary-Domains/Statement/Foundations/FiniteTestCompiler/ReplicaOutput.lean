import Statement.Foundations.FiniteDecision.CircuitImages
import Statement.Foundations.FiniteTestTemplates.CopyFrames

/-! # The numbered output of the fixed four-law template -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Effective

set_option synthInstance.maxSize 2048

def ReplicaOutput (p : Inversion) (T : Graph) : Prop :=
  ∃ r : FixedRows, ∃ H : SimpleGraph (GlobalGraph (columns p.clause r)),
    ∃ e : GlobalGraph (columns p.clause r) ≃ Fin T.n,
      (∀ j, List.ofFn (r j).word = (rows laws)[j].letters) ∧
      (∀ x y, H.Adj x y ↔ globalEdge (columns p.clause r) x y ∨
        globalEdge (columns p.clause r) y x) ∧ label H e = T

end BoundaryDomains.Template
