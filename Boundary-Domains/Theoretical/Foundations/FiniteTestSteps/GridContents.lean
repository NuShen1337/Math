import Theoretical.Foundations.FiniteTestSteps.RowCodes

/-! # Reading and representing an arbitrary integral matrix -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem stored_all (U : IntBlock d) : ∃ c, stored d c = U := by
  let e : Fin (d*d) ≃ Fin d × Fin d := finProdFinEquiv.symm
  have he (i : Fin (d*d)) := Alphabet.onto (U (e i).1 (e i).2)
  choose f hf using he
  obtain ⟨c,hc⟩ := item_all f
  refine ⟨c,Matrix.ext fun i j => ?_⟩
  have hi := hc (finProdFinEquiv (i,j))
  have hj := hf (finProdFinEquiv (i,j))
  simp only [e,Equiv.symm_apply_apply] at hj
  exact (congrArg read hi).trans hj

theorem stored_read {δ c : A → ℕ} (hd : Run Zero δ) (hc : Run Zero c) :
    Readable (fun a => stored (δ a) (c a)) := by
  have hi : Run Zero (fun p : A × ℕ × ℕ => p.2.1) := Run.snd.left
  have hj : Run Zero (fun p : A × ℕ × ℕ => p.2.2) := Run.snd.right
  have ht := item_run (hc.comp Run.fst) (hj.nadd ((hd.comp Run.fst).nmul hi))
  exact ⟨_,Run.decode.comp ht,fun _ _ _ => rfl⟩

end BoundaryDomains.FiniteTest
