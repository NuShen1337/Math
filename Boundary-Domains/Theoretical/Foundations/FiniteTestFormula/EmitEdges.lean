import Theoretical.Foundations.FiniteTestFormula.EmitMatrix
import Theoretical.Foundations.FiniteTestFormula.GraphAccess

/-! # Scanning all ordered vertex pairs and emitting the edge clauses -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem edge_term {G : A → Graph} (hg : Pull graphInput S G) (d : ℕ) (ε : ℚ)
    (hx : Quick S x) (hy : Quick S y) :
    Writes S (fun a => edgesTest (G a) d ε (x a) (y a)) := by
  have h := (write_input hx).mul d (write_input hy)
  exact Writes.ite (graph_adjacent hg hx hy) (h.window d ε (write_gram hx hy)) (.literal _)

theorem edge_terms (d : ℕ) (ε : ℚ) :
    Writes graphInput (fun G => Term.total G.n fun i => Term.total G.n (edgesTest G d ε i)) := by
  apply Writes.total graph_order
  apply Writes.total graph_order.up
  exact edge_term (Pull.up.comp Pull.up) d ε Quick.index.up Quick.index

end BoundaryDomains.Bounded
