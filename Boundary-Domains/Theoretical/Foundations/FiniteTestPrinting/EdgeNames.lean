import Theoretical.Foundations.FiniteTestPrinting.AdjacencyTest
import Theoretical.Foundations.FiniteTestPrinting.WeightTest

/-! # Directed and undirected adjacency of arbitrary decoded candidates -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

set_option synthInstance.maxSize 2048

variable [Fintype I] [Fintype W]

include h hf hx hy

theorem Legible.vertex_edge : Test S (fun d => globalEdge (batch (C.plan (f d)) r)
    (C.vertex r (f d) (x d)) (C.vertex r (f d) (y d))) := by
  let number := fun (i : B → ℕ) d => i d / Fintype.card (Address r)
  let w := fun i d => shade I (J (f d)) (number i d / Fintype.card (J (f d)))
  let l := fun i z d =>
    Template.location (C.plan (f d)) r (C.read (f d) (number i d)) (w i d) z
  exact ((letter_known r hx).pair (letter_known r hy)).branch
    (r := fun z d => globalEdge (batch (C.plan (f d)) r) (l x z.1 d) (l y z.2 d))
    (fun z => h.edge hf (hx.div (.const _)) (hy.div (.const _)) r (w x) (w y) z.1 z.2)

end BoundaryDomains.Bounded
