import Paper.Foundations.ClauseGraph.ClauseMachine
import Theoretical.Foundations.TapeComposition.OneMachine

/-! # One machine for both order-one readings after a reduction to 3-CNF -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset Filter Topology
open scoped Classical ComplexOrder

open Turing FiniteTest

theorem single_transfer (P : Problem) (hp : Reduces P source)
    {z : ℚ} (hz : 0 ≤ z) (hu : z < 1) :
    ∃ f : P.Input → Formula,
      (∃ M : TM2ComputableInPolyTime P.write (queryCode z) (request ∘ f),
        ∀ i, Finite (M.tm.Γ i)) ∧
      ∀ x F, (P.yes x ↔ (f x).rows ≤ optimum F (graph (f x)).G.Adj 1 z) ∧
        (P.yes x ↔ (f x).rows ≤ capped F (graph (f x)).G.Adj 1 z) := by
  obtain ⟨f,⟨M,_⟩,hf⟩ := FiniteTape.collapse ((FiniteTape.pipeline_iff P source).mp hp)
  obtain ⟨⟨N,_⟩,_,hs⟩ := order_one_reduction hz hu
  refine ⟨f,FiniteTape.compose_binary (v := formulaCode) ⟨M⟩ ⟨N⟩,fun x F => ?_⟩
  obtain ⟨ha,hb⟩ := (hs (f x)).2.2 F
  exact ⟨(hf x).trans ha,(hf x).trans hb⟩

end BoundaryDomains.ThreeCNF
