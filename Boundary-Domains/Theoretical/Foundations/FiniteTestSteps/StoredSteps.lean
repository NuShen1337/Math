import Theoretical.Foundations.FiniteTestSteps.UpdatedBlock

/-! # Iteration on a stored matrix at a varying finite order -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {δ : A → ℕ} {M N : ∀ a, IntBlock (δ a)}

theorem iterate_read (hm : Readable M) (hd : Run Zero δ) :
    Readable (fun p : A × ℕ => iterateMatrix (M p.1) p.2) := by
  obtain ⟨i,hi,he⟩ := (identity_read δ).code hd
  obtain ⟨g,hg,hs⟩ := update_read hm hd
  let f (a : A) (k : ℕ) : ℕ := Nat.rec (i a) (fun j c => g (a,j,c)) k
  have hf : Run Zero (fun p : A × ℕ => f p.1 p.2) :=
    Run.steps (T := f) hi hg fun _ _ => rfl
  apply (stored_read (hd.comp Run.fst) hf).ext
  rintro ⟨a,k⟩
  change stored (δ a) (f a k) = iterateMatrix (M a) k
  induction k with
  | zero => exact he a
  | succ k ih =>
    change stored (δ a) (g (a,k,f a k)) = _
    rw [hs,ih,iterateMatrix]

theorem integer_test_run {n : A → ℕ} (hm : Readable M) (hd : Run Zero δ) (hn : Run Zero n) :
    Computes Zero (fun a => integerTest (M a) (n a)) := by
  have hq := integer_nat hn
  have hi := (identity_read δ).scale (integer_mul hq hq)
  have hu := hi.sub (hm.adjoint.mul hm hd)
  have hr : Readable (fun a => residual (M a) (n a)) := hu.ext (by simp [residual,pow_two])
  have hx : Run Zero (@Prod.fst A ℕ) := Run.fst
  have hs := (hr.comp hx).mul (iterate_read hr hd) (hd.comp hx)
  exact (integer_nonneg (hs.trace (hd.comp hx))).all_lt hd

end BoundaryDomains.FiniteTest
