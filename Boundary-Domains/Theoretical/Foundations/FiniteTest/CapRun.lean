import Theoretical.Foundations.FiniteTest.QueryRun

/-! # A bounded maximum over all positive orders under a cap -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem cap_run (h : Computes Zero query) : Run Zero cap := by
  let R (p : Order) (k : ℕ) := running p.1 p.2.2 k
  let step (w : Order × ℕ × ℚ) := max w.2.2 (value (w.1.1,w.2.1+1,w.1.2.2))
  have hr : Run Zero step :=
    Run.snd.right.qmax ((value_run h).comp
      (Run.fst.left.pair (Run.snd.left.succ.pair Run.fst.right.right)))
  exact Run.loop (T := R) Run.snd.left (Run.const 0) hr (fun _ _ => rfl)

end BoundaryDomains.FiniteTest
