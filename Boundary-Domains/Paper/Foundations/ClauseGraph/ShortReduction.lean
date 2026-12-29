import Paper.Foundations.ClauseGraph.ClauseMachine
import Theoretical.Foundations.ClauseGraph.PadWords
import Theoretical.Foundations.TapeComposition.OneMachine

/-! # A single graph query for clauses of width at most three -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset Filter Topology
open scoped Classical ComplexOrder

open Turing FiniteTest Bounded

theorem padding_machine :
    BinaryMachine shortCode formulaCode pad ∧ StepReduction shortProblem source := by
  have hp : BinaryMachine shortCode formulaCode pad := (emitted pad_word).finite_alphabet
  refine ⟨hp,?_⟩
  obtain ⟨M,_⟩ := hp
  exact ⟨short_injective,formula_injective,pad,⟨M⟩,fun p => (pad_iff p).symm⟩

theorem short_machine (z : ℚ) :
    ∃ M : TM2ComputableInPolyTime shortCode (queryCode z) (request ∘ pad),
      ∀ i, Finite (M.tm.Γ i) := by
  obtain ⟨M,_⟩ := padding_machine.1
  obtain ⟨N,_⟩ := query_machine z
  exact FiniteTape.compose_binary (v := formulaCode) ⟨M⟩ ⟨N⟩

theorem short_threshold (p : List ShortClause) (F : Coeff) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    let q := pad p
    p.length ≤ q.rows ∧ q.rows ≤ 2*p.length ∧ (graph q).n = 3*q.rows ∧
      (shortSAT p ↔ q.rows ≤ optimum F (graph q).G.Adj 1 z) ∧
      (shortSAT p ↔ q.rows ≤ capped F (graph q).G.Adj 1 z) := by
  obtain ⟨hv,_,_,ho,hc⟩ := thresholds (pad p) F hz hu
  exact ⟨(padded_count p).1,(padded_count p).2,hv,(pad_iff p).symm.trans ho,
    (pad_iff p).symm.trans hc⟩

theorem short_reduction (F : Coeff) {z : ℚ} (hz : 0 ≤ z) (hu : z < 1) :
    FiniteTape.Step shortProblem (orderOne F z) ∧ FiniteTape.Step shortProblem (capOne F z) := by
  have h := short_machine z
  have ht (p : List ShortClause) := (short_threshold p F (z := z)
    (by exact_mod_cast hz) (by exact_mod_cast hu)).2.2.2
  exact ⟨⟨short_injective,query_injective z,request ∘ pad,h,fun p => (ht p).1⟩,
    ⟨short_injective,query_injective z,request ∘ pad,h,fun p => (ht p).2⟩⟩

end BoundaryDomains.ThreeCNF
