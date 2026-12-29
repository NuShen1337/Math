import Paper.Inverse.Programs.DivisionRead

/-! # Recovering the factor two before reading a single expression -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}
variable [Fintype V] [DecidableEq V]

theorem half_scale_charge (f : Expr V) (m : ℕ) (ha : Feasible F A) (ht : 0 ≤ t)
    {C : ℝ} (hC : coverScale m f ≤ 2*C) :
    badCount (eval (A ∘ Sum.inl) f) (C*t) ≤
      badCount (eval A (coverTest m)) t +
      m * badCount (eval (A ∘ Sum.inl) f * (1-A (.inr true))) t +
      m.choose 2 * ∑ i, occurrence i f * badCount (eval A (crossing i)) t := by
  let U := A (.inr false)
  let Y := 1 - A (.inr true)
  let B := eval (A ∘ Sum.inl) f
  have hu : ‖U‖ ≤ 1 := ha.norm _
  have hy : ‖Y‖ ≤ 2 := (norm_sub_le _ _).trans ((add_le_add
    (projection_one d).norm_le_one (ha.norm _)).trans_eq (by norm_num))
  have hw := weight_nonneg f
  have hl := length_nonneg f
  have h₁ := badCount_left (eval_bound ha.restrict f) (eval A (coverTest m)) ht
  have h₂ := orbit_count (B*Y) hu ht m
  have h₃ := crossing_sum B hu hy (mul_nonneg hl ht) m
  have h₄ := expression_crossing f ha.restrict (ha (.inr false)).1 ht
  have hcross : badCount (B*U-U*B) (lengthWeight f*t) ≤
      ∑ i, occurrence i f * badCount (eval A (crossing i)) t := by
    simp only [eval_crossing]
    exact h₄
  have h₅ := h₃.trans (Nat.mul_le_mul_left _ hcross)
  have hj := (badCount_add (B * eval A (coverTest m))
    (∑ j ∈ Finset.range m, U^j*(B*Y)*(U^j)ᴴ)
    (mul_nonneg hw ht) (by positivity : 0 ≤ (m:ℝ)*t)).trans (Nat.add_le_add h₁ h₂)
  have hh := (badCount_add _ (∑ j ∈ Finset.range m, (B*U^j-U^j*B)*Y*(U^j)ᴴ)
    (by positivity : 0 ≤ weight f*t+(m:ℝ)*t)
    (by positivity : 0 ≤ (m.choose 2:ℕ)*(lengthWeight f*t*2))).trans (Nat.add_le_add hj h₅)
  have hi : (2:ℂ) • B = B * eval A (coverTest m) +
      (∑ j ∈ Finset.range m, U^j*(B*Y)*(U^j)ᴴ) +
      ∑ j ∈ Finset.range m, (B*U^j-U^j*B)*Y*(U^j)ᴴ := by
    rw [eval_cover]
    exact cover_identity m B Y U (fun j => (U^j)ᴴ)
  rw [← hi] at hh
  have hn : 0 ≤ C := by linarith [scale_nonneg m f]
  rw [← badCount_scalar B (by norm_num : (2:ℂ) ≠ 0) (mul_nonneg hn ht)]
  apply le_trans _ hh
  apply badCount_mono _ (by positivity)
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  unfold coverScale at hC
  linarith [mul_le_mul_of_nonneg_right hC ht]

end BoundaryDomains.Program
