import Theoretical.Inverse.Division.Commutation
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Inverse.Division.PowerCharge
import Theoretical.Inverse.Orders.Cover

/-! # Reading a divided polynomial list without a cyclicity assumption -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}
variable [Fintype V] [DecidableEq V]

theorem cover_charge (f : Expr V) (m : ℕ) (ha : Feasible F A) (ht : 0 ≤ t)
    {C : ℝ} (hC : coverScale m f ≤ C) :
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
  have hn := (scale_nonneg m f).trans hC
  rw [← badCount_scalar B (by norm_num : (2:ℂ) ≠ 0) (mul_nonneg hn ht)]
  apply le_trans _ hh
  apply badCount_mono _ (by positivity)
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  unfold coverScale at hC
  nlinarith [mul_le_mul_of_nonneg_right hC ht,mul_nonneg hn ht]

variable [Fintype J]

theorem divided_read (L : J → Expr V) (hm : 0 < m) (ha : Feasible F A) (ht : 0 ≤ t) :
    numerator L (commonScale L m*t) (A ∘ Sum.inl) ≤
      m * numerator (divide L m) t A := by
  rw [divided_cost,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (cover_charge (L j) m ha ht (scale_le m L j)).trans ?_
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add ((Nat.add_comm _ _).le.trans
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hm) _)) (Nat.le_mul_of_pos_left _ hm)

theorem price_divided_read (F : Coeff) (L : J → Expr V) (d : ℕ) (hm : 0 < m) (ht : 0 ≤ t) :
    price F L d (commonScale L m*t) ≤ m * price F (divide L m) d t := by
  obtain ⟨A,ha,hx⟩ := price_attained F (divide L m) d t
  rw [← hx,← mul_div_assoc,← Nat.cast_mul]
  exact (price_le _ _ ha.restrict).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (divided_read L hm ha ht)) (by positivity))

end BoundaryDomains.Program
