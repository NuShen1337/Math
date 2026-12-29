import Theoretical.Inverse.StackClock.PrefixCount

/-! # A uniform price for any prefix with a prescribed accuracy -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem first_terms (hu : UnitStream u) (hs : 0 < s) (hs' : s < 1)
    (f : ℕ → ℝ) (hr : 0 ≤ r) (h : ∀ i < n, u i-r ≤ f i) :
    ∑ i ∈ range n, weightAt s i * (1-f i) ≤ debit s u+r := by
  have he : ∑ i ∈ range n, weightAt s i * (1-u i) ≤ debit s u := by
    rw [debit,series]
    apply (hu.compl.sums hs hs').summable.sum_le_tsum
    exact fun i _ => mul_nonneg (weight_nonneg _ _) (hu.compl i).1
  have hg := (weight_sum hs hs').summable.sum_le_tsum (range n) (fun i _ => weight_nonneg s i)
  rw [(weight_sum hs hs').tsum_eq] at hg
  have hv : 1/(2-s^2) ≤ 1 := by
    apply (div_le_iff₀ (by nlinarith)).mpr
    nlinarith
  refine le_trans ?_ (add_le_add he (mul_le_of_le_one_left hr (hg.trans hv)))
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [h i (mem_range.mp hi)]) (weight_nonneg _ _)

theorem estimate_prefix (hu : UnitStream u) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1)
    {f : ℕ → Square d} (hd : 0 < d) (hr : 0 ≤ r)
    (h : ∀ i < n, IsProjection (f i)) (g : ∀ i < n, u i-r ≤ ((f i).rank:ℝ)/d) :
    (missing (stack p d n).H (levels f n)).trace.re ≤ size d n * (debit p u+r) := by
  rw [prefix_trace p hd h]
  exact mul_le_mul_of_nonneg_left (first_terms hu hp hp' _ hr g) (by positivity)

end BoundaryDomains.Controller
