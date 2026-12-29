import Theoretical.Foundations.LoopQuotient.CoveredNames
import Theoretical.Foundations.LoopQuotient.IndexScan
import Theoretical.Foundations.LoopQuotient.AdjacencyWord
import Paper.Foundations.FiniteTestLoops.ClockedPrinter
import Statement.Foundations.EffectiveGraphs.GraphCombinators

/-! # Printing a graph from a list of names with repetitions -/

namespace BoundaryDomains.Bounded

open scoped Classical

open Effective
open FiniteTest hiding Test

theorem quotient_printer {A : Type} {V : A → Type} (w : A → List Bool)
    (H : ∀ a, SimpleGraph (V a)) (n : A → ℕ) (name : ∀ a, Fin (n a) → V a)
    (cover : ∀ a, Function.Surjective (name a)) (eq edge : A → ℕ → ℕ → Prop)
    (heq : ∀ a (i j : Fin (n a)), eq a i.val j.val ↔ name a i = name a j)
    (he : ∀ a (i j : Fin (n a)), edge a i.val j.val ↔ (H a).Adj (name a i) (name a j))
    (hn : Quick (base w) n)
    (hq : Test (extend (extend (base w))) (fun x => eq x.1.1 x.1.2 x.2))
    (ht : Test (extend (extend (base w))) (fun x => edge x.1.1 x.1.2 x.2)) :
    ∃ g : A → Graph, Transduces w (fun a => graphCode (g a)) ∧
      ∀ a, ∃ e : V a ≃ Fin (g a).n, label (H a) e = g a := by
  choose e h using fun a => covered_numbering (cover a) (heq a)
  let g := fun a => label (H a) (e a)
  refine ⟨g, emitted ?_, fun a => ⟨e a,rfl⟩⟩
  let b := fun a i j => edge a (labelAt (eq a) (n a) i) (labelAt (eq a) (n a) j)
  refine emit_adjacency g b ?_ (scan_width hn hq) (scan_edge hn hq ht)
  change ∀ a (i j : Fin (labelCount (eq a) (n a))),
    b a i.val j.val ↔ (H a).Adj ((e a).symm i) ((e a).symm j)
  intro a i j
  rw [h a i, h a j]
  exact he a ⟨_,(labelAt_spec i.isLt).1⟩ ⟨_,(labelAt_spec j.isLt).1⟩

end BoundaryDomains.Bounded
