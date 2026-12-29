import Theoretical.Foundations.Attained.CircuitLogic
import Theoretical.Foundations.Attained.CodeOrder

/-! # Effective output predicates on coded transcripts -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {x y q : A → ℕ} {p : A → Net} {a : A → Board}

theorem test_accepts (hq : Run Zero q) (hp : Run Zero p) (hx : Run Zero x) :
    Computes Zero (fun u => accepts (q u) (p u) (x u)) := by
  have hw := run_network hq hp.right.left hx hp.left
  have hi : Run Zero (fun b : (A × ℕ) × ℕ => b.1.2) := Run.fst.right
  have hj : Run Zero (@Prod.snd (A × ℕ) ℕ) := Run.snd
  have hpair := hi.npair hj
  have hA : Run Zero (fun b : (A × ℕ) × ℕ => b.1.1) := Run.fst.left
  have hc := hp.right.right.right.comp hA
  exact (((hc.left.bit hpair).or (bit_equal (hw.comp Run.fst.left) hj hc.right hpair)).all_lt
    ((hq.nadd hp.left).comp Run.fst)).ex_lt hp.right.right.left

theorem observe (ha : Run Zero a) (hx : Run Zero x) :
    Computes Zero (fun u => accepts (a u).1 (a u).2.2.1 (x u)) :=
  test_accepts ha.left ha.right.right.left hx

theorem arc_test (hg : Run Zero q) (hx : Run Zero x) (hy : Run Zero y) :
    Computes Zero (fun u => arc (q u) (x u) (y u)) :=
  (hx.nlt hy).and (hg.bit (hx.npair hy))

theorem sign_order (b : Board) : Acyclic (signed b) := by
  rintro _ _ (h|h) <;> exact h.1

theorem response_digits (b : Board) {i : ℕ} (hi : i < 2^b.1) :
    response b (digits b.1 i) = true ↔ accepts b.1 b.2.2.1 i := by
  simp [response,index_digits hi]

end BoundaryDomains.Attained
