import Paper.Foundations.FiniteTestTemplates.TemplateOrders
import Theoretical.Foundations.FiniteDecision.RelabelPrint

/-! # Ordering the vertices of the replicated system in a finite array -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective Template FiniteTest
open scoped Classical

variable {d : ℕ}

open Compiler
set_option synthInstance.maxSize 2048

theorem labelled_tests (p : Inversion) {r : FixedRows} (h : Realizes r)
    (e : GlobalGraph (columns p.clause r) ≃ Fin d) :
    hardScores p (label (undirected (globalEdge (columns p.clause r)) (global_irrefl _)) e) := by
  let H := undirected (globalEdge (columns p.clause r)) (global_irrefl _)
  have hs := template_orders p.clause h H (fun _ _ => Iff.rfl)
  dsimp only at hs
  rw [(Fintype.card_congr e).trans (Fintype.card_fin _)] at hs
  refine ⟨fun i hi => ?_,?_⟩
  · rw [label_optimum,label_optimum]
    exact hs.1 i hi
  · rw [label_soft]
    exact hs.2

end BoundaryDomains.Bounded
