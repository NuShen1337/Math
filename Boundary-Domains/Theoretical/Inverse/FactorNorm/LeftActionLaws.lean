import Theoretical.Inverse.FactorNorm.LeftActionBounds

/-! # The ring norm and the C* inequality for left multiplication -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem FiniteFactor.leftNorm_zero (F : FiniteFactor τ) : leftNorm τ 0 = 0 := by
  apply le_antisymm _ (F.leftNorm_nonneg 0)
  apply F.leftNorm_le 0 le_rfl
  intro Y
  simp [(F.length_zero 0).mpr rfl]

theorem FiniteFactor.leftNorm_scale (F : FiniteFactor τ) (c : ℂ) (X : R) :
    leftNorm τ (c • X) ≤ ‖c‖ * leftNorm τ X := by
  apply F.leftNorm_le _ (mul_nonneg (norm_nonneg c) (F.leftNorm_nonneg X))
  intro Y
  rw [smul_mul_assoc,F.length_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.leftNorm_bound X Y) (norm_nonneg _)

theorem FiniteFactor.leftNorm_neg (F : FiniteFactor τ) (X : R) :
    leftNorm τ (-X) = leftNorm τ X := by
  have h (A : R) : leftNorm τ (-A) ≤ leftNorm τ A := by
    simpa using F.leftNorm_scale (-1) A
  exact le_antisymm (h X) (by simpa using h (-X))

theorem FiniteFactor.leftNorm_add (F : FiniteFactor τ) (X Y : R) :
    leftNorm τ (X+Y) ≤ leftNorm τ X + leftNorm τ Y := by
  apply F.leftNorm_le _ (add_nonneg (F.leftNorm_nonneg _) (F.leftNorm_nonneg _))
  intro Z
  rw [add_mul,add_mul]
  exact (F.length_add _ _).trans (add_le_add (F.leftNorm_bound X Z) (F.leftNorm_bound Y Z))

theorem FiniteFactor.leftNorm_sub (F : FiniteFactor τ) (X Y : R) :
    leftNorm τ (X-Y) ≤ leftNorm τ X + leftNorm τ Y := by
  simpa [sub_eq_add_neg,F.leftNorm_neg] using F.leftNorm_add X (-Y)

theorem FiniteFactor.leftNorm_mul (F : FiniteFactor τ) (X Y : R) :
    leftNorm τ (X*Y) ≤ leftNorm τ X * leftNorm τ Y := by
  apply F.leftNorm_le _ (mul_nonneg (F.leftNorm_nonneg _) (F.leftNorm_nonneg _))
  intro Z
  rw [mul_assoc,mul_assoc]
  exact (F.leftNorm_bound X _).trans (mul_le_mul_of_nonneg_left
    (F.leftNorm_bound Y Z) (F.leftNorm_nonneg _))

theorem FiniteFactor.leftNorm_cstar (F : FiniteFactor τ) (X : R) :
    leftNorm τ X * leftNorm τ X ≤ leftNorm τ (star X * X) := by
  have h0 := F.leftNorm_nonneg (star X * X)
  have h : leftNorm τ X ≤ Real.sqrt (leftNorm τ (star X * X)) := by
    apply F.leftNorm_le _ (Real.sqrt_nonneg _)
    intro Y
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (nonneg_length _ _))
    rw [mul_pow,Real.sq_sqrt h0,F.length_sq]
    calc
      _ = pairing τ Y (star X * X * Y) := by simp [pairing,squareTwo,mul_assoc]
      _ ≤ _ := F.pair_bound _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (F.leftNorm_bound _ _) (nonneg_length _ _)
      _ = _ := by ring
  rw [← sq]
  exact (pow_le_pow_left₀ (F.leftNorm_nonneg _) h 2).trans_eq (Real.sq_sqrt h0)

end BoundaryDomains.Tracial
