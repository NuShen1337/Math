import Theoretical.Inverse.FiberSum.SumRead
import Paper.Inverse.TraceAlgebra.MeanTrace

/-! # How much normalized rank can be lost by rounding one fiber -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem row_mass [Fintype W] {P : Table W d} (hp : ∀ i, IsProjection (P i))
    {A : Square d} (ha : IsProjection A) (he : ‖(∑ i, P i)-A‖ ≤ x) :
    score P ≤ (A.rank:ℝ)/d + x := by
  have ht := (Complex.re_le_norm (Tracial.mean ((∑ i, P i)-A))).trans
    ((Tracial.mean_norm _).trans he)
  have hs : (Tracial.mean (∑ i, P i)).re = score P := by
    simp only [Tracial.mean,trace_sum,score,totalRank,Nat.cast_sum,
      fun i => (hp i).trace_eq_rank,← Complex.ofReal_natCast,← Complex.ofReal_sum,
      ← Complex.ofReal_div,Complex.ofReal_re]
  rw [Tracial.mean_sub,Complex.sub_re,hs,Tracial.mean_projection ha,
    Complex.ofReal_re] at ht
  linarith

end BoundaryDomains.Minimum
