import Theoretical.Inverse.StackClock.PriceSequence
import Theoretical.Inverse.Discount.DiscountSum

/-! # The finite trace equals a weighted sum of the missing normalized ranks -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem prefix_step (s : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range (n+1), weightAt s t * (1-u t) =
    (1-u 0)/2 + ratio s * ∑ t ∈ range n, weightAt s t * (1-u (t+1)) := by
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [weightAt,pow_zero,pow_succ]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

theorem prefix_trace (p : ℚ) {f : ℕ → Square d} (hd : 0 < d)
    (h : ∀ t < n, IsProjection (f t)) :
    (missing (stack p d n).H (levels f n)).trace.re =
      size d n * ∑ t ∈ range n, weightAt p t * (1-((f t).rank:ℝ)/d) := by
  induction n generalizing f with
  | zero =>
    have hz : (stack p d 0).H=0 := rfl
    rw [missing,hz,Matrix.zero_mul,Matrix.mul_zero,trace_zero,Complex.zero_re,sum_range_zero,mul_zero]
  | succ n ih =>
    let g := fun i => f (i+1)
    have he := ih (f:=g) (fun t ht => h _ (by omega))
    rw [stack,attach,levels,pair_missing,Plateau.pair_trace,Complex.add_re,
      first_deficit (h _ (by omega)),missing_discount,trace_smul,smul_eq_mul,
      ← Complex.ofReal_ratCast,← Complex.ofReal_pow,Complex.re_ofReal_mul,he,
      prefix_step (p:ℝ) (fun i => ((f i).rank:ℝ)/d),size_eq,size_eq,ratio]
    unfold g
    push_cast
    have ht : (d:ℝ) ≠ 0 := by positivity
    field_simp
    ring

end BoundaryDomains.Controller
