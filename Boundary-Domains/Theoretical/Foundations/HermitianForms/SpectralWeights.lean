import Statement.Foundations.Groups.GroupData
import Theoretical.Foundations.HermitianForms.Triangle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Summing the scalar estimate over pairwise changes of basis -/

noncomputable section
namespace BoundaryDomains.Forms

open Finset

variable {ι : Type*} [Fintype ι]

theorem side_sum {a : ℝ} (ha : 0 ≤ a) (b w : ι → ℝ)
    (h : ∑ j, w j = 2) (h' : ∑ j, w j * b j = 1-a) :
    (a-1/3)^2/2048 ≤ ∑ j, w j * side a (b j) := by
  have e (j : ι) : w j * side a (b j) =
      w j * (a*(a-1/3)^2/2048 + (1+3*a)/(8*(1-a))*(a-1)) +
      w j*b j * ((a-1/3)^2/2048 + 2*((1+3*a)/(8*(1-a)))) := by
    unfold side
    ring
  simp_rw [e]
  rw [sum_add_distrib,← sum_mul,← sum_mul,h,h']
  linarith [mul_nonneg ha (sq_nonneg (a-1/3))]

theorem weights_lower (a : ι → ℝ) (w : ι → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i < 1)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (h : ∀ i, ∑ j, w i j = 2)
    (h' : ∀ i, ∑ j, w i j * a j = 1-a i) :
    (∑ i, (a i-1/3)^2) / 512 ≤
      2 * ∑ i, ∑ j, w i j * (a i/(1-a i)*(a j/(1-a j))-1/4) := by
  have hrow : (∑ i, (a i-1/3)^2) / 2048 ≤
      ∑ i, ∑ j, w i j * side (a i) (a j) := by
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_le_sum fun i _ => side_sum (ha i) a (w i) (h i) (h' i)
  have hcol : (∑ i, (a i-1/3)^2) / 2048 ≤
      ∑ i, ∑ j, w i j * side (a j) (a i) := by
    rw [sum_comm]
    refine hrow.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [hs i j]
  have hboth := add_le_add hrow hcol
  have hu : (∑ i, (a i-1/3)^2) / 2048 + (∑ i, (a i-1/3)^2) / 2048 ≤
      ∑ i, ∑ j, w i j * (a i/(1-a i)*(a j/(1-a j))-1/4) := by
    apply hboth.trans
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i j)
    unfold side
    linarith [scalar_certificate (ha i) (ha' i) (ha j) (ha' j)]
  linarith

theorem triangle_bound {energy crossing variance : ℝ}
    (h : variance/512 ≤ crossing) (h' : energy ≤ 45*variance) :
    energy/23040 ≤ crossing := by
  linarith

theorem common_metric_bound {crossing energy delta eta a : ℝ}
    (hd : 0 ≤ delta) (he : 0 ≤ eta)
    (ht : energy/23040 ≤ crossing) (hc : crossing ≤ 12*eta + energy/46080 + 14*a)
    (ha : a^2 ≤ delta * energy) :
    energy ≤ 2^42*(delta+eta) := by
  by_contra! h
  have h0 : 0 < energy := by linarith
  have h1 : energy^2 ≤ (26*46080)^2*((delta+eta)*energy) := by
    by_cases h' : a ≤ eta
    · have h₂ : energy ≤ 26*46080*eta := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h₂ h0.le,mul_nonneg hd h0.le,mul_nonneg he h0.le]
    · have h₂ : energy ≤ 26*46080*a := by linarith
      have h₃ := pow_le_pow_left₀ h0.le h₂ 2
      nlinarith [mul_nonneg he h0.le]
  nlinarith [mul_lt_mul_of_pos_right h h0, mul_nonneg (add_nonneg hd he) h0.le]

end BoundaryDomains.Forms
