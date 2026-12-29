import Theoretical.Foundations.Attained.PairRun
import Theoretical.Foundations.Oracle.RatRules

/-! # Computing the endpoint adjustment and comparison threshold -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem bias_eq (a : Board) :
    bias a = if accepts a.1 a.2.2.1 0 ↔ accepts a.1 a.2.2.1 (2^a.1-1) then 0 else 1 := by
  have hz : 0 < 2^a.1 := by positivity
  have hs : 2^a.1-1 < 2^a.1 := by omega
  simp only [bias,Bool.eq_iff_iff,← digits_zero a.1,← digits_max a.1,response_digits _ hz,
    response_digits _ hs]

theorem bias_run : Run Zero bias := by
  have ha : Run Zero (@id Board) := Run.id
  have ht := (word_bound ha.left).nsub (Run.const 1)
  exact (((observe ha (Run.const 0)).iff (observe ha ht)).ite
    (Run.const 0) (Run.const 1)).ext fun _ => (bias_eq _).symm

theorem cut_run : Run Zero cut :=
  (Run.id.right.right.right.toRat.qsub bias_run.toRat).qdiv (Run.const 2)

end BoundaryDomains.Attained
