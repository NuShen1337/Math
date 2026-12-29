import Paper.Foundations.EtrInput.BothPrinters
import Statement.Foundations.EtrInput.EtrHardness
import Theoretical.Foundations.EtrInput.AssignmentExtension
import Theoretical.Foundations.FiniteDecision.ClauseCode
import Theoretical.Foundations.FiniteDecision.ReductionClosure

/-! # Only the middle reduction uses the cited ETR-INV theorem -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem name_reduction : Reduces feasibility equations := by
  obtain ⟨M,_⟩ := name_machine
  exact Reduces.one (A := feasibility) (B := equations)
    expression_injective text_injective rewrite ⟨M⟩ equation_iff

theorem index_reduction : Reduces boundedInversion inversion := by
  obtain ⟨M,_⟩ := index_machine
  exact Reduces.one (A := boundedInversion) (B := inversion)
    write_injective inversion_injective compact ⟨M⟩ compaction

theorem source_step (h : OrdinaryInversion) : Reduces equations boundedInversion := by
  obtain ⟨f,hf,he⟩ := h
  exact Reduces.one (A := equations) (B := boundedInversion)
    text_injective write_injective f hf (fun p =>
      (finiteRoot_iff p).symm.trans ((he p).trans (finiteInversion_iff _)))

theorem inversion_input (h : OrdinaryInversion) : InversionHardness :=
  name_reduction.trans ((source_step h).trans index_reduction)

end BoundaryDomains.EtrInput
