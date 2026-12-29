import Statement.Foundations.FiniteTestLoops.LoopFrame
import Statement.Foundations.FiniteDecision.TermCode

/-! # Unary fields in the two graph problem encodings -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

def unaryAt (w : List Bool) (k : ℕ) :=
  ∑ i ∈ Finset.range w.length, if ∀ j ≤ i, w[k+j]? = some true then 1 else 0

abbrev graphInput : Frame Graph := base graphCode

abbrev inversionInput : Frame Inversion := base inversionCode

end BoundaryDomains.Bounded
