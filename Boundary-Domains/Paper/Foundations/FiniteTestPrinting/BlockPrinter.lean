import Theoretical.Foundations.FiniteTestPrinting.PrintNames
import Theoretical.Foundations.FiniteTestPrinting.EdgeNames
import Theoretical.Foundations.FiniteTestPrinting.PrintCover
import Paper.Foundations.LoopQuotient.QuotientPrinter
import Paper.Inverse.SharedScore.GlobalWitness

/-! # A clocked printer for every readable finite family of short-row blocks -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

open Effective
open FiniteTest hiding Test

set_option synthInstance.maxSize 2048

theorem block_printer [Fintype I] [Fintype W] (C : BlockInput A V J W) (h : Legible C)
    (r : I → Row W) :
    ∃ g : A → Graph, Transduces C.word (fun a => graphCode (g a)) ∧
      ∀ a, ∃ e : GlobalGraph (batch (C.plan a) r) ≃ Fin (g a).n,
        label (undirected (globalEdge (batch (C.plan a) r)) (global_irrefl _)) e = g a := by
  let L := fun a => batch (C.plan a) r
  let H := fun a => undirected (globalEdge (L a)) (global_irrefl _)
  let n := fun a => capacity r (J a)
  let name := fun a (i : Fin (n a)) => C.vertex r a i.val
  let eq := fun a i j => C.vertex r a i = C.vertex r a j
  let edge := fun a i j => (H a).Adj (C.vertex r a i) (C.vertex r a j)
  refine quotient_printer C.word H n name (vertex_cover C r) eq edge
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (h.volume Pull.id r) ?_ ?_
  · exact h.same_vertex (Pull.up.comp Pull.up) Quick.index.up Quick.index r
  · exact (h.vertex_edge (Pull.up.comp Pull.up) Quick.index.up Quick.index r).or
      (h.vertex_edge (Pull.up.comp Pull.up) Quick.index Quick.index.up r)

end BoundaryDomains.Bounded
