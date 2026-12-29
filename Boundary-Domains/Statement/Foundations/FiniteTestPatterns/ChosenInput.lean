import Statement.Foundations.FiniteTestPatterns.ChooseLaws
import Statement.Foundations.FiniteTestPrinting.BlockInput

/-! # The same input tape with a pair of shared sign registers -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

def BlockInput.switches (C : BlockInput A V J W) (c : ∀ a, J a → Option I) :
    BlockInput A (fun a => V a ⊕ Bool) J (Switched W I) :=
  ⟨C.word,fun a => (C.plan a).switched (c a),C.index⟩

end BoundaryDomains.Bounded
