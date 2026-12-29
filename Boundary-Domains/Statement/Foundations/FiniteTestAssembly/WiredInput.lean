import Statement.Foundations.FiniteTestPrinting.BlockInput
import Statement.Foundations.FiniteTestAssembly.StencilFamily

/-! # The private-register expansion retains the original block counter -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

def BlockInput.withLinks (C : BlockInput A V J W) (U : Type) :
    BlockInput A (fun a => V a ⊕ J a × U) J (W ⊕ U) :=
  ⟨C.word,fun a => (C.plan a).expand U,C.index⟩

end BoundaryDomains.Bounded
