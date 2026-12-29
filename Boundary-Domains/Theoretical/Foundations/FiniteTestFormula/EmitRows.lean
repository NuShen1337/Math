import Theoretical.Foundations.FiniteTestFormula.EmitMatrix

/-! # Printing all constraints on individual vertices -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem vertex_term (real : Bool) (d : ℕ) (hx : Quick S x) :
    Writes S (fun a => vertexTest real d (x a)) := by
  have hp := write_input hx
  have hc : Writes S (fun a => if real then imag d (input (x a)) else Term.const 0) := by
    cases real
    · exact Writes.literal _
    · exact hp.imaginary d
  exact (hp.adjoint.equalities d hp).plus (((hp.mul d hp).equalities d hp).plus hc)

theorem vertex_terms (real : Bool) (d : ℕ) (hn : Quick S n) :
    Writes S (fun a => Term.total (n a) (vertexTest real d)) :=
  Writes.total (v := fun _ => vertexTest real d) hn (vertex_term real d Quick.index)

end BoundaryDomains.Bounded
