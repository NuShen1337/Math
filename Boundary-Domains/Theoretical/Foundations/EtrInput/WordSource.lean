import Statement.Foundations.EtrInput.EtrHardness
import Theoretical.Foundations.EtrInput.AssignmentExtension

/-! # Restricting an ordinary word machine to well-formed inputs -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem restrict_machine {f : Bits → Bits}
    (M : Turing.TM2ComputableInPolyTime id id f)
    (h : ∀ p, ∃ r, f (text p) = write r ∧ (root p ↔ satisfies r)) :
    OrdinaryInversion := by
  choose g he hg using h
  refine ⟨g,?_,fun p => (finiteRoot_iff p).trans ((hg p).trans (finiteInversion_iff _).symm)⟩
  refine Nonempty.intro ⟨M.toTM2ComputableAux,M.time,?_⟩
  intro p
  rw [← he]
  exact M.outputsFun (text p)

end BoundaryDomains.EtrInput
