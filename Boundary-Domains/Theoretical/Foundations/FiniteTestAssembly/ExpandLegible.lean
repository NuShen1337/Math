import Statement.Foundations.FiniteTestAssembly.WiredInput
import Theoretical.Foundations.FiniteTestPrinting.BlockTest

/-! # The new private registers require only block equality -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

theorem Legible.withLinks {C : BlockInput A V J W} (h : Legible C) (U : Type) :
    Legible (C.withLinks U) := by
  refine ⟨h.1,?_⟩
  rintro (a|u) (b|v)
  · apply (h.2 a b).ext
    intro d
    simp only [BlockInput.withLinks,Stencil.expand,BlockInput.read,Sum.inl.injEq]
  · exact (Test.bool false).ext (fun _ => by simp [BlockInput.withLinks,Stencil.expand])
  · exact (Test.bool false).ext (fun _ => by simp [BlockInput.withLinks,Stencil.expand])
  · apply ((h.same_index (Pull.up.comp Pull.up) Quick.index.up Quick.index).and
      (Known.const u v)).ext
    intro d
    simp only [BlockInput.withLinks,Stencil.expand,BlockInput.read,Sum.inr.injEq,Prod.mk.injEq]

end BoundaryDomains.Bounded
