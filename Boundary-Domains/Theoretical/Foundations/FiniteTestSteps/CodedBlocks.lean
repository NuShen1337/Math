import Statement.Foundations.FiniteTestSteps.DecodedTable
import Theoretical.Foundations.FiniteTestSteps.GaussianProduct
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Effective retrieval of the numerator and its two coordinates -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r s i j b v δ : A → ℕ}

theorem cell_run (hd : Run Zero δ) (hv : Run Zero v) (hi : Run Zero i) (hj : Run Zero j) :
    Run Zero (fun a => cell (δ a) (v a) (i a) (j a)) :=
  (hj.nadd (hd.nmul hi)).nadd ((hd.nmul hd).nmul hv)

theorem signed_digit_run (hb : Run Zero b) (hr : Run Zero r) (hi : Run Zero i) :
    Run Zero (fun a => (signedDigit (b a) (r a) (i a) : ℚ)) := by
  have hm := ((Run.const 2).nmul hb).succ
  refine (((hr.ndiv (hm.npow hi)).nmod hm).toRat.qsub hb.toRat).ext ?_
  intro a
  rw [signedDigit,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rfl

theorem offset_run (hb : Run Zero b) (hr : Run Zero r) (hs : Run Zero s) (hi : Run Zero i) :
    Run Zero (fun a => offsetValue (b a) (r a) (s a) (i a)) :=
  integer_run (signed_digit_run hb hr hi) (signed_digit_run hb hs hi)

theorem numerator_read {x : A → Supplied} (hx : Run Zero x) (hv : Run Zero v) :
    Readable (fun a => numerator (x a) (v a)) := by
  have ha : Run Zero (@Prod.fst A (ℕ × ℕ)) := Run.fst
  have hc := hx.comp ha
  have hi := cell_run hc.left.right.left (hv.comp ha) Run.snd.left Run.snd.right
  exact ⟨_,offset_run hc.right.left hc.right.right.left hc.right.right.right hi,fun _ _ _ => rfl⟩

end BoundaryDomains.FiniteTest
