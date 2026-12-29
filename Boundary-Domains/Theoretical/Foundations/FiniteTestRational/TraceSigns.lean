import Theoretical.Foundations.FiniteTestRational.ScaleHermitian
import Theoretical.Foundations.Tables.Compactness

/-! # Exact rational comparison of the total column count -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem integer_trace {b : ℕ} (U : IntBlock d) (hb : 0 < b)
    (h : IsProjection (unpack b U)) : ((U.trace.re : ℤ) : ℝ) = b * ((unpack b U).rank:ℝ) := by
  rw [GaussianInt.intCast_re,scalarMap_trace,scalar_unpack U hb,trace_smul,
    smul_eq_mul,h.trace_eq_rank]
  simp

theorem signed_score [Fintype V] {b : ℕ} (U : V → IntBlock d) (hd : 0 < d)
    (hb : 0 < b) (h : ∀ v, IsProjection (unpack b (U v))) (t : ℚ) :
    t*d*b ≤ ∑ x, (((U x).trace.re : ℤ) : ℚ) ↔
      (t:ℝ) ≤ score (rationalTable b U) := by
  have hu : ∑ x, (((U x).trace.re : ℤ) : ℝ) = (totalRank (rationalTable b U) : ℝ)*b := by
    rw [totalRank,Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun v _ => (integer_trace (U v) hb (h v)).trans (mul_comm _ _)
  rw [score,le_div_iff₀ (by positivity : 0 < (d:ℝ)),
    ← mul_le_mul_iff_left₀ (show 0 < (b:ℝ) by positivity),← hu]
  exact_mod_cast Iff.rfl

end BoundaryDomains.FiniteTest
