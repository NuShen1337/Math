import Paper.Foundations.ClauseGraph.OrderOneTargets
import Theoretical.Foundations.ClauseGraph.RecordPrefix
import Theoretical.Foundations.ClauseGraph.QueryLength
import Paper.Foundations.FiniteTestLoops.ClockedPrinter
import Theoretical.Foundations.LoopMachine.TransferPrinter

/-! # One binary machine writes the same threshold instance for both reductions -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective FiniteTest Bounded
open scoped Classical

theorem graph_machine : BinaryMachine formulaCode graphCode graph :=
  (emitted print_graph).finite_alphabet

theorem query_machine (z : ℚ) : BinaryMachine formulaCode (queryCode z) request :=
  (emitted (print_query z)).finite_alphabet

theorem reductions (F : Coeff) {z : ℚ} (hz : 0 ≤ z) (hu : z < 1) :
    StepReduction source (orderOne F z) ∧ StepReduction source (capOne F z) := by
  obtain ⟨M,_⟩ := query_machine z
  refine ⟨⟨formula_injective,query_injective z,request,⟨M⟩,?_⟩,
    ⟨formula_injective,query_injective z,request,⟨M⟩,?_⟩⟩
  · intro p
    have h := (thresholds p F (z:=z) (by exact_mod_cast hz) (by exact_mod_cast hu)).2.2.2.1
    simpa [source,orderOne,request] using h
  · intro p
    have h := (thresholds p F (z:=z) (by exact_mod_cast hz) (by exact_mod_cast hu)).2.2.2.2
    simpa [source,capOne,request] using h

theorem order_one_reduction {z : ℚ} (hz : 0 ≤ z) (hu : z < 1) :
    BinaryMachine formulaCode (queryCode z) request ∧
    (∀ F, StepReduction source (orderOne F z) ∧ StepReduction source (capOne F z)) ∧
    ∀ p : Formula,
      (graph p).n = 3*p.rows ∧
      (queryCode z (request p)).length ≤
        9*(formulaCode p).length^2 + 5*(formulaCode p).length + 8 + (ratCode z).length ∧
      ∀ F, (satisfiable p ↔ p.rows ≤ optimum F (graph p).G.Adj 1 z) ∧
        (satisfiable p ↔ p.rows ≤ capped F (graph p).G.Adj 1 z) := by
  refine ⟨query_machine z,fun F => reductions F hz hu,
    fun p => ⟨vertices p,request_bound z p,fun F => ?_⟩⟩
  exact (thresholds p F (z:=z) (by exact_mod_cast hz) (by exact_mod_cast hu)).2.2.2

end BoundaryDomains.ThreeCNF
