import Statement.Inverse.Estimates.WeightData
import Theoretical.Foundations.Coefficients.FieldSupport
import Theoretical.Inverse.LocalEstimates.ErrorSums
import Theoretical.Inverse.LocalEstimates.ErrorProducts
import Theoretical.Inverse.Estimates.GaugeRank

/-! # Rank comparisons with the separated and Hilbert–Schmidt losses -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q l k r : ℕ} {z : ℝ} {a : Allowance}
    {X Y Z : Block ℂ m n} {U V : Block ℂ n p}

theorem Permits.lower (h : Permits a k) (hl : l ≤ k) : Permits a l := by
  intro he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) a.nonnegative) (h he)

theorem Near.lower_rank {P A : Square d} (h : Near a k P A) (hp : IsProjection P)
    (hl : Permits a k) : (P.rank:ℝ) ≤ A.rank + a.charge k := by
  cases ha : a.method <;> simp only [Near,small,Allowance.charge,ha] at h ⊢
  · obtain ⟨R,hR,hr⟩ := h
    have he : ‖P - (A+R)‖ < 1 := by rw [← sub_sub];exact hR.trans_lt (hl ha)
    have hn := (hp.rank_of_close he).trans (rank_add_bound A R)
    exact (show (P.rank:ℝ) ≤ (A.rank:ℝ)+R.rank by exact_mod_cast hn).trans
      (add_le_add_right hr _)
  · exact (rank_gap hp A).trans (add_le_add_right h _)

theorem small.proj {P : Square d} (hp : IsProjection P) (h : (P.rank:ℝ) ≤ a.charge k) :
    small a k P := by
  cases ha : a.method <;> simp only [small,Allowance.charge,ha] at h ⊢
  · exact ⟨P,by rw [sub_self,norm_zero];exact mul_nonneg (Nat.cast_nonneg _) a.nonnegative,h⟩
  · rwa [projection_energy hp]

theorem Near.rank_bound {P Q : Square d} (h : Near a k P Q)
    (hp : IsProjection P) (hq : IsProjection Q) (ht : Permits a k) :
    |(P.rank:ℝ) - Q.rank| ≤ a.charge k := by
  have h₁ := h.lower_rank hp ht
  have h₂ := h.rev.lower_rank hq ht
  rw [abs_le]
  constructor <;> linarith

theorem Near.nested {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q)
    (he : P*Q = Q) (ht : (P.rank:ℝ) ≤ Q.rank + a.charge k) : Near a k P Q := by
  have hr := hp.diff hq he
  have hh := hr.trace_eq_rank
  rw [trace_sub,hp.trace_eq_rank,hq.trace_eq_rank] at hh
  have hr' : (P.rank:ℝ) - Q.rank = (P-Q).rank := by exact_mod_cast hh
  exact small.proj hr (by linarith)

end BoundaryDomains.Gauge
