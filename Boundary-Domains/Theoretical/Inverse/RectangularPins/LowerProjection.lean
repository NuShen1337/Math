import Theoretical.Inverse.Comparison.TraceFactor
import Theoretical.Inverse.TraceMetric.TraceExpansions
import Theoretical.Inverse.Comparison.CopyTrace

/-! # Monotonicity and dimension bounds for unnormalized projection traces -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem mtrace_complement (F : FiniteFactor τ) [Fintype J] {P Q : Matrix J J R}
    (hp : Proj P) (hq : Proj Q) (h : Q*P=Q) : mtrace τ Q ≤ mtrace τ P := by
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,hp.1,hq.1] at h'
  have hc : Proj (P-Q) := by
    constructor
    · rw [conjTranspose_sub,hp.1,hq.1]
    · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hp.2,h',h,hq.2,sub_self,sub_zero]
  have ht := projection_trace_nonneg F hc
  simp only [mtrace,Matrix.sub_apply,F.trace_sub,Complex.sub_re,sum_sub_distrib] at ht
  exact sub_nonneg.mp ht

theorem mtrace_bound (F : FiniteFactor τ) [Fintype J] {P : Matrix J J R}
    (hp : Proj P) : mtrace τ P ≤ Fintype.card J := by
  have h := mtrace_complement F (proj_one R J) hp (Matrix.mul_one _)
  rwa [mtrace_one F] at h

theorem mtrace_cyclic (F : FiniteFactor τ) [Fintype I] [Fintype J]
    (X : Matrix I J R) (Y : Matrix J I R) : mtrace τ (X*Y) = mtrace τ (Y*X) := by
  simp only [mtrace,Matrix.mul_apply,tau_sum F,Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => congrArg Complex.re (F.cyclic _ _)

end BoundaryDomains.RankRing
