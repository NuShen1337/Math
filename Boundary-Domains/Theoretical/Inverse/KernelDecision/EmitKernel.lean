import Theoretical.Inverse.KernelDecision.EmitLetters

/-! # Uniform construction of the real feasibility query -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}
variable {A : Type} [Alphabet A] {u v w : A → ℕ} {f : A → Packet}

theorem emit_row (hf : Run Zero f) (hu : Run Zero u) :
    Draws (fun a => rowExpr (f a) (u a)) := by
  have hf' : Run Zero (fun p : ((A × ℕ) × ℕ) × ℕ => f p.1.1.1) :=
    hf.comp Run.fst.left.left
  have hu' : Run Zero (fun p : ((A × ℕ) × ℕ) × ℕ => u p.1.1.1) :=
    hu.comp Run.fst.left.left
  have hq : Run Zero (fun p : ((A × ℕ) × ℕ) × ℕ => coeff (f p.1.1.1) (u p.1.1.1) p.2) :=
    Run.decode.comp (get_run hf' hu' Run.snd (Run.const 0))
  have hw := wire_run hu' Run.snd hf'.right.left
  exact emit_csum (hf.right.right.right.left.comp Run.fst.left)
    (emit_prod ((run_const.comp hq).pair (Run.const (.const 0)))
      (hw.run Run.id Run.fst.left.right Run.fst.right))

theorem emit_path (hf : Run Zero f) (hd : Run Zero w) (hu : Run Zero u) (hv : Run Zero v) :
    Run Zero (fun a => pathEq (f a) (w a) (u a) (v a)) := by
  have ha := (wire_run hu hv (Run.const 0)).equalities
    (emit_coords 2 (Run.const 0) (Run.const 0)) hd
  have hgate := gate_run (hf.comp Run.fst) (hu.comp Run.fst) (hv.comp Run.fst) Run.snd
  have hx := wire_run (hu.comp Run.fst) (hv.comp Run.fst) Run.snd
  have hy := wire_run (hu.comp Run.fst) (hv.comp Run.fst) Run.snd.succ
  have he := hy.equalities (hgate.mul hx (hd.comp Run.fst)) (hd.comp Run.fst)
  exact run_plus.comp (ha.pair (term_sum hf.right.left he))

theorem emit_equation (hf : Run Zero f) (hd : Run Zero w) (hu : Run Zero u) :
    Run Zero (fun a => rowEq (f a) (w a) (u a)) := by
  have ha := term_sum hf.right.right.right.left
    (emit_path (hf.comp Run.fst) (hd.comp Run.fst) (hu.comp Run.fst) Run.snd)
  have hb := (emit_row hf hu).equalities (emit_target (Run.const 0)) hd
  exact run_plus.comp (ha.pair hb)

theorem emit_operators (hf : Run Zero f) (hd : Run Zero w) :
    Run Zero (fun a => unitaries (f a) (w a)) := by
  have hx := emit_input (A:=A × ℕ) Run.snd
  exact term_sum hf.left
    ((hx.adjoint.mul hx (hd.comp Run.fst)).equalities (emit_target (Run.const 1)) (hd.comp Run.fst))

theorem emit_test (hf : Run Zero f) (hd : Run Zero w) :
    Run Zero (fun a => test (f a) (w a)) := by
  have he := (emit_coords 2 (Run.const 0) (Run.const 0)).equalities (emit_target (Run.const 0)) hd
  have hn := term_gap (run_times.comp ((Run.const scalar).pair he)) (Run.const (.const 1))
  have ht := term_sum hf.right.right.left (emit_equation (hf.comp Run.fst) (hd.comp Run.fst) Run.snd)
  exact run_plus.comp (hn.pair (run_plus.comp ((emit_operators hf hd).pair ht)))

end BoundaryDomains.KernelDecision
