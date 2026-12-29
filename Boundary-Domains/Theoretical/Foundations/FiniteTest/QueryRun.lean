import Theoretical.Foundations.FiniteTest.PeakQuery
import Theoretical.Foundations.Oracle.RatRules

/-! # Threshold inversion at a fixed order -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem atRank_run : Run Zero atRank := by
  have T : Run Zero (@Prod.fst Order ℕ) := Run.fst
  have k : Run Zero (@Prod.snd Order ℕ) := Run.snd
  exact T.left.pair (T.right.left.pair (T.right.right.pair (k.toRat.qdiv T.right.left.toRat)))

theorem peak_run (h : Computes Zero query) : Run Zero peak := by
  have T : Run Zero (@Prod.fst Order ℕ) := Run.fst
  have k : Run Zero (@Prod.snd Order ℕ) := Run.snd
  have a := h.comp atRank_run
  exact Run.of_graph (((k.neqNat (Run.const 0)).or a).and
    (a.comp (T.pair k.succ)).not) peak_spec

theorem value_run (h : Computes Zero query) : Run Zero value :=
  (peak_run h).toRat.qdiv Run.snd.left.toRat

end BoundaryDomains.FiniteTest
