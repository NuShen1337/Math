import Theoretical.Foundations.FiniteTape.SupportedReduction
import Paper.Foundations.FiniteDecision.EtrCompleteness

/-! # Real-feasibility completeness using only finite internal alphabets -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2 Finset FiniteTest
open scoped Classical

variable {K Λ σ : Type} {Γ : K → Type} {s : Finset (Σ k, Γ k)} {k : K}
variable {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}

theorem fixed_complete (source : InversionHardness) (real : Bool) :
    ReducesWithFiniteStacks (ratioProblem real) feasibility ∧
    ∀ P, ReducesWithFiniteStacks P feasibility →
      ReducesWithFiniteStacks P (ratioProblem real) := by
  obtain ⟨hc,hr,_⟩ := fixed_etr_complete source
  have h : CompleteExistsReal (ratioProblem real) := by
    cases real
    · exact hc
    · exact hr
  refine ⟨(pipeline_iff _ _).mp h.1,fun P hP => ?_⟩
  exact (pipeline_iff _ _).mp (h.2 P ((pipeline_iff _ _).mpr hP))

end BoundaryDomains.FiniteTape
