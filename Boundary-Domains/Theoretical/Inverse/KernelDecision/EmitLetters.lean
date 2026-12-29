import Statement.Inverse.KernelDecision.KernelTests
import Theoretical.Foundations.FiniteTest.ArrayProduct
import Theoretical.Foundations.Oracle.BoundedSum
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Computing the padded letter stream and its finite bound -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}
variable {A : Type} [Alphabet A] {u v w : A → ℕ} {f : A → Packet}

theorem lookup_tail (n t : ℕ) :
    lookup n t = ((fun p : ℕ => p.unpair.2)^[t] n).unpair.1 := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => rw [lookup,Function.iterate_succ_apply,ih]

theorem lookup_run (hu : Run Zero u) (hv : Run Zero v) :
    Run Zero (fun a => lookup (u a) (v a)) := by
  have h := hv.loop (T:=fun a n => (fun p : ℕ => p.unpair.2)^[n] (u a))
    (step:=fun z => z.2.2.unpair.2) hu Run.snd.right.unpair.right
    (fun _ _ => Function.iterate_succ_apply' _ _ _)
  exact h.unpair.left.ext (fun a => (lookup_tail _ _).symm)

theorem get_run (hf : Run Zero f) (hu : Run Zero u) (hv : Run Zero v) (hw : Run Zero w) :
    Run Zero (fun a => get (f a) (u a) (v a) (w a)) :=
  lookup_run (lookup_run (lookup_run hf.right.right.right.right hu) hv) hw

theorem bound_run (hf : Run Zero f) : Run Zero (fun a => bound (f a)) := by
  have h : Run Zero (fun p : A × ℕ => (2*vars (f p.1))^p.2) :=
    ((Run.const 2).nmul (hf.comp Run.fst).left).npow Run.snd
  exact h.nsum hf.right.left.succ

theorem conditional {p : A → Prop} [DecidablePred p] {g h : A → ArrayExpr}
    (hp : Computes Zero p) (hg : Draws g) (hh : Draws h) :
    Draws (fun a => if p a then g a else h a) := by
  unfold Draws at *
  exact ((hp.comp Run.fst.left).ite hg hh).ext fun a => by split <;> simp_all

theorem gate_run (hf : Run Zero f) (hu : Run Zero u) (hv : Run Zero v) (hw : Run Zero w) :
    Draws (fun a => gate (f a) (u a) (v a) (w a)) := by
  have h := (get_run hf hu hv hw.succ).unpair
  exact conditional (h.left.nlt hf.left)
    (conditional (h.right.neqNat (Run.const 0)) (emit_input h.left) (emit_input h.left).adjoint)
    (emit_target (Run.const 1))

theorem wire_run (hu : Run Zero u) (hv : Run Zero v) (hw : Run Zero w) :
    Draws (fun a => wire (u a) (v a) (w a)) :=
  emit_coords 3 (hu.npair hv) hw

end BoundaryDomains.KernelDecision
