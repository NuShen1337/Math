import Theoretical.Foundations.TapeComposition.OneMachine
import Paper.Foundations.EtrInput.EtrInputResult

/-! # One polynomial-time machine in each direction for orders eleven and twenty-two -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Turing FiniteTape FiniteTest Effective Template

theorem single_complete (h : OrdinaryInversion) (real : Bool) :
    Step (ratioProblem real) equations ∧
    (∀ P, ReducesWithFiniteStacks P equations → Step P (ratioProblem real)) ∧
    Step (ratioProblem real) feasibility ∧
    ∀ P, InExistsReal P → Step P (ratioProblem real) := by
  obtain ⟨hc,hf,hr⟩ := named_complete h real
  refine ⟨collapse_step hf text_injective,fun P hp =>
    collapse_step (hr P hp) graph_injective,?_,fun P hp => ?_⟩
  · exact (single_iff (Q := feasibility) expression_injective).mp hc.1
  · exact (single_iff (Q := ratioProblem real) graph_injective).mp (hc.2 P hp)

theorem single_formula (real : Bool) :
    (∃ M : TM2ComputableInPolyTime graphCode text (rewrite ∘ fixedFormula real),
      ∀ i, Finite (M.tm.Γ i)) ∧
    ∀ T, reachesRatio real T ↔ root (rewrite (fixedFormula real T)) := by
  obtain ⟨V,_⟩ := name_machine
  refine ⟨compose_binary (formula_machine real) ⟨V⟩,fun T => ?_⟩
  exact ((fixed_real_query real).2 T).1.trans (equation_iff _)

theorem single_reduction (h : OrdinaryInversion) (real : Bool) (P : Problem)
    (hp : InExistsReal P) :
    ∃ f : P.Input → Graph, (∃ M : TM2ComputableInPolyTime P.write graphCode f,
      ∀ i, Finite (M.tm.Γ i)) ∧ ∀ x, P.yes x ↔ reachesRatio real (f x) := by
  obtain ⟨_,_,f,hm,hf⟩ := (single_complete h real).2.2.2 P hp
  exact ⟨f,hm,hf⟩

end BoundaryDomains.EtrInput
