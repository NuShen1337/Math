import Theoretical.Foundations.FiniteTestFormula.RatioRead
import Theoretical.Foundations.FiniteTestFormula.WordInputs
import Theoretical.Foundations.FiniteTestFormula.EmitSums

/-! # The trace threshold and its real slack variable -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem trace_term (d : ℕ) (hx : Quick S x) :
    Writes S (fun a => Term.total d fun i => (input (x a) i i).1) :=
  Writes.fixed d (v := fun a i => (input (x a) i i).1) (fun i => (write_input hx i i).1)

theorem trace_terms (d : ℕ) (hn : Quick S n) :
    Writes S (fun a => traces (n a) d) := by
  unfold traces
  apply Writes.total hn
  exact trace_term d Quick.index

theorem trace_score (d : ℕ) (hn : Quick S n) :
    Writes S (fun a => totalTest (n a) d ((n a:ℚ)/11)) := by
  have ht := Writes.fixed d (v := fun a _ => Term.const ((n a:ℚ)/11))
    (fun _ => writes_ratio hn)
  exact (trace_terms d hn).gap (ht.plus (.literal slack.sq))

end BoundaryDomains.Bounded
