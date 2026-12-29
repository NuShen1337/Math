import Statement.Foundations.Attained.SignCode
import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # Effective evaluation of a straight-line output network -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {x y g t q : A → ℕ}

theorem bit_equal (hx : Run Zero x) (hy : Run Zero y) (hg : Run Zero g) (ht : Run Zero t) :
    Computes Zero (fun a => (x a).testBit (y a) = (g a).testBit (t a)) :=
  ((hx.bit hy).iff (hg.bit ht)).ext fun _ => Bool.eq_iff_iff.symm

theorem test_gate (hg : Run Zero g) (hx : Run Zero x) (hy : Run Zero y) (ht : Run Zero t) :
    Computes Zero (fun a => zeroInputs (g a) (x a) (y a) (t a)) := by
  have hj : Run Zero (@Prod.snd A ℕ) := Run.snd
  exact (((hg.comp Run.fst).bit ((hx.comp Run.fst).npair hj)).imp
    ((hy.comp Run.fst).bit hj).not).all_lt ht

theorem run_network (hq : Run Zero q) (hg : Run Zero g) (hx : Run Zero x) (ht : Run Zero t) :
    Run Zero (fun a => wires (q a) (g a) (x a) (t a)) := by
  have ha : Run Zero (fun p : A × ℕ × ℕ => p.2.2) := Run.snd.right
  have hj : Run Zero (fun p : A × ℕ × ℕ => p.2.1) := Run.snd.left
  have hi := (hq.comp Run.fst).nadd hj
  exact Run.loop (T := fun a => wires (q a) (g a) (x a)) ht
    (hx.nmod ((Run.const 2).npow hq)) ((test_gate (hg.comp Run.fst) hj ha hi).ite
      (ha.nadd ((Run.const 2).npow hi)) ha) fun _ _ => by rw [wires]

end BoundaryDomains.Attained
