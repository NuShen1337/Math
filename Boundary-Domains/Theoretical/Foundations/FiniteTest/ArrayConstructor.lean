import Theoretical.Foundations.FiniteTest.PairConstructor

/-! # Variable arrays, adjoints and scalar diagonals -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {A B : Type} [Alphabet A] [Alphabet B] {p : A → ArrayExpr}
  {i j : B → ℕ} {f : B → A} {a b : A → ℕ} {z : A → ℚ}

theorem Draws.run (hp : Draws p) (hf : Run Zero f) (hi : Run Zero i) (hj : Run Zero j) :
    Run Zero (fun x => p (f x) (i x) (j x)) :=
  Run.comp hp ((hf.pair hi).pair hj)

theorem emit_coords (k : ℕ) (ha : Run Zero a) (hb : Run Zero b) :
    Draws (fun x => coords k (a x) (b x)) := by
  have hn (c : ℕ) : Run Zero (fun p : (A × ℕ) × ℕ =>
      (k,a p.1.1,b p.1.1,p.1.2,p.2,c)) :=
    (Run.const k).pair ((ha.comp Run.fst.left).pair ((hb.comp Run.fst.left).pair
      (Run.fst.right.pair (Run.snd.pair (Run.const c)))))
  exact (run_coord.comp (hn 0)).pair (run_coord.comp (hn 1))

theorem emit_input (ha : Run Zero a) : Draws (fun x => input (a x)) :=
  emit_coords 1 ha (Run.const 0)

theorem Draws.adjoint (hp : Draws p) : Draws (fun x => adj (p x)) := by
  have h : Run Zero (fun z : (A × ℕ) × ℕ => p z.1.1 z.2 z.1.2) :=
    hp.run Run.fst.left Run.snd Run.fst.right
  exact h.left.pair (term_neg h.right)

theorem emit_target (hz : Run Zero z) : Draws (fun x => target (z x)) := by
  have h : Run Zero (fun w : (A × ℕ) × ℕ => z w.1.1) := hz.comp Run.fst.left
  have he : Computes Zero (fun w : (A × ℕ) × ℕ => w.1.2 = w.2) :=
    Run.fst.right.neqNat Run.snd
  exact he.ite ((term_sq (run_const.comp h)).pair (Run.const _)) (Run.const _)

end BoundaryDomains.FiniteTest
