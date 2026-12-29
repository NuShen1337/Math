import Statement.Foundations.FiniteTestCompiler.PlugNumbers
import Theoretical.Foundations.FiniteTestFormula.ReadFields

/-! # Computing port numbers by a fixed number of tests on the parsed packet -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

theorem Access.clause {q : A → Packet} (hq : Access S q) (hn : Quick S n) (a : Port) :
    Quick S (fun i => fromClause (n i) (q i) a) := by
  rcases hq with ⟨t,u,v,w⟩
  cases a
  · exact .const 0
  · exact .const 0
  · exact (t.eq (.const 0)).ite u.succ (.const 0)
  · exact (t.eq (.const 1)).ite u.succ (.const 0)
  · exact (t.eq (.const 1)).ite v.succ (.const 0)
  · exact (t.eq (.const 1)).ite w.succ hn.succ
  · exact (t.eq (.const 2)).ite u.succ (.const 0)
  · exact (t.eq (.const 2)).ite v.succ (.const 0)

theorem paired_signal (hn : Quick S n) (hx : Quick S x) (a : Port) :
    Quick S (fun i => fromPair (n i) (x i) a) := by
  cases a <;> first | exact hx.div hn.succ | exact hx.mod hn.succ | exact hn.succ | exact .const 0

theorem idle_signal (hn : Quick S n) (a : Port) :
    Quick S (fun i => fromIdle (n i) a) := by
  cases a <;> first | exact hn.succ | exact .const 0

end BoundaryDomains.Bounded
