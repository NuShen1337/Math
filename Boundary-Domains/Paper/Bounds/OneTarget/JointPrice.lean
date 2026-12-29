import Paper.Bounds.OneTarget.TargetPrice
import Paper.Inverse.OrderWindow.JointTheorem
import Theoretical.Foundations.Coefficients.Realification

/-! # The variable pair of field losses on one cubic graph -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] {G : V → V → Prop} {F : Coeff}
  {b k n t p d : ℕ} {u v x : ℝ}


theorem joint_spread (siegel : Factor.SiegelFourSquares) (r : ℕ)
    (hu : 0 ≤ u) (ha : IsAlgebraic ℚ u) (hv : 0 ≤ v) (hb : IsAlgebraic ℚ v) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧ 0 < Q ∧
      (∀ F, soft F A.Adj = Q) ∧
      (∀ p : ℕ, p.Prime → ∀ F : Coeff,
        endpointBill F A.Adj Q p = {(0,endpointLoss F u v)}) ∧
      ∀ (p n t d : ℕ) (P : Square d) (F : Coeff), Setup A.Adj 1 Q n t →
        Measured F A.Adj 1 Q n t p P → 0 < mass P := by
  obtain ⟨Y,f,A,Q,_,_,hc,hr,hg,hq,hx,hs,hd,_⟩ := Joint.joint_realization siegel
    hu ha hv hb (α := 1/2) (by norm_num) (by norm_num) r
  have := hc.nonempty
  have hm (F : Coeff) (d : ℕ) (h : 0 < d) : optimum F A.Adj d 0 < (Q:ℝ) := by
    exact lt_of_le_of_lt (hd F d h) ((sub_lt_self _ (by positivity)).trans_le
      ((strict_le_complex _ _).trans ((strict_le_soft _ _).trans (hs .complex).le)))
  have hk : 0 < Q := by
    have h0 : (0:ℝ) ≤ optimum .complex A.Adj 1 0 :=
      (score_nonneg _).trans (fits_zero .complex A.Adj 1 le_rfl).le_optimum
    exact_mod_cast h0.trans_lt (hm .complex 1 Nat.one_pos)
  refine ⟨Y,f,A,Q,hc,hr,hg,hk,hs,?_,?_⟩
  · intro p hp F
    have hi : strict .gaussian A.Adj = (Q:ℝ)-u-v :=
      (rational_eq_gaussian A.Adj le_rfl).symm.trans hq
    have he : strict .real A.Adj = (Q:ℝ)-v := (real_eq_complex A.Adj le_rfl).trans hx
    rw [at_limit hk (hs .complex) F hp]
    suffices (Q:ℝ)-strict F A.Adj = endpointLoss F u v by rw [this]
    cases F <;> simp only [endpointLoss,hq,hx,hi,he] <;> ring
  · intro p n t d P F hS hP
    exact trace_pos_of_missing hS Nat.one_pos hk (by simpa using hm F) hP

end BoundaryDomains.Bounds.Capacity
