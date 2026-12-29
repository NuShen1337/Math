import Theoretical.Inverse.Segments.StepColumn

/-! # Transport estimates using only column restriction -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem restricted_norm (T : Square d) (hq : IsProjection Q) : ‖T*Q‖ ≤ ‖T‖ :=
  (norm_mul_le T Q).trans (mul_le_of_le_one_right (norm_nonneg _) hq.norm_le_one)

theorem restricted_change (hpq : P*Q = Q) (hq : IsProjection Q) (T : Square d) :
    ‖T*Q-Q‖ ≤ ‖T-P‖ := by
  simpa only [sub_mul,hpq] using restricted_norm (T-P) hq

theorem step_norm (h₀ : 0 ≤ z) (h₁ : z ≤ 1/4)
    (hx : ‖B*X‖ ≤ z*‖X‖) (hy : ‖B*Y‖ ≤ z*‖Y‖) (hu : ‖X‖ ≤ 2)
    (he : (1-B)*Y = (1-B)*X) : ‖Y-X‖ ≤ 6*z := by
  have hh : Y-X = B*Y-B*X := by
    rw [sub_mul,sub_mul,Matrix.one_mul,Matrix.one_mul] at he
    rw [sub_eq_sub_iff_add_eq_add] at he ⊢
    exact he.trans (add_comm _ _)
  have hb : ‖Y-X‖ ≤ z*‖Y‖+z*‖X‖ := by
    rw [hh]
    exact (norm_sub_le ..).trans (add_le_add hy hx)
  have hw : ‖Y‖ ≤ ‖Y-X‖ + ‖X‖ := by simpa only [sub_add_cancel] using norm_add_le (Y-X) X
  have hn : ‖Y‖ ≤ 4 := by
    linarith only [hw,hb,hu,mul_le_mul_of_nonneg_right h₁ (norm_nonneg Y),
      mul_le_mul_of_nonneg_right h₁ (norm_nonneg X)]
  linarith only [hb,mul_le_mul_of_nonneg_left hn h₀,mul_le_mul_of_nonneg_left hu h₀]

theorem travel_step (hp : IsProjection P) (hq : IsProjection Q) (hpq : P*Q = Q)
    (hu : A*U = U) (ht : C*T = T) (hb : (1-B)*U = (1-B)*(T*Q))
    (hl : ‖B*C‖ ≤ z) (hr : ‖B*A‖ ≤ z) (hz : 0 ≤ z) (hw : z ≤ 1/4)
    (he : ‖T-P‖ ≤ t) (hn : t ≤ 1) : ‖U-Q‖ ≤ t+6*z := by
  have hx : ‖B*(T*Q)‖ ≤ z*‖T*Q‖ := by
    have hh := (norm_mul_le (B*C) (T*Q)).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    rwa [Matrix.mul_assoc B C,← Matrix.mul_assoc C,ht] at hh
  have hy : ‖B*U‖ ≤ z*‖U‖ := by
    have hh := (norm_mul_le (B*A) U).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    rwa [Matrix.mul_assoc,hu] at hh
  have h₂ : ‖T*Q‖ ≤ 2 := by
    apply (restricted_norm T hq).trans
    have hh := norm_add_le (T-P) P
    rw [sub_add_cancel] at hh
    linarith only [hh,hp.norm_le_one,he,hn]
  exact (norm_sub_le_norm_sub_add_norm_sub U (T*Q) Q).trans (by
    linarith only [step_norm hz hw hx hy h₂ hb,restricted_change hpq hq T,he])

end BoundaryDomains.Cubic
