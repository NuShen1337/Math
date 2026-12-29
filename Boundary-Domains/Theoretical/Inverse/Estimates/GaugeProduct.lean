import Theoretical.Inverse.Estimates.GaugeNorm
import Theoretical.Inverse.Orders.Cover

/-! # Multiplying on either side, without changing the normalization -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q : ℕ} {z δ L M : ℝ} {g : Kind} {X Y : Block ℂ m n}

theorem column_norm (X : Block ℂ m n) (j : Fin n) :
    ‖(WithLp.toLp 2 (X.col j) : EuclideanSpace ℂ (Fin m))‖^2 = ∑ i, ‖X i j‖^2 := by
  rw [PiLp.norm_eq_of_L2,Real.sq_sqrt]
  · rfl
  · exact sum_nonneg fun _ _ => sq_nonneg _

theorem hs_mul (A : Block ℂ p m) (ha : ‖A‖ ≤ 1) (X : Block ℂ m n) :
    energy (A*X) ≤ energy X := by
  rw [energy_entries,energy_entries]
  refine sum_le_sum fun j _ => ?_
  rw [← column_norm,← column_norm]
  apply pow_le_pow_left₀ (norm_nonneg _)
  let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (X.col j)
  have h := (l2_opNorm_mulVec A v).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  exact h

theorem Estimate.mul_left (h : Estimate g d z δ L X) {A : Block ℂ p m} (ha : ‖A‖ ≤ 1) :
    Estimate g d z δ L (A*X) := by
  cases g with
  | rank => exact (Nat.cast_le.mpr (rank_mul_le_right _ _)).trans h
  | frobenius => exact (hs_mul A ha X).trans h
  | separate =>
    obtain ⟨R,hr,hr'⟩ := h
    refine ⟨A*R,?_,(Nat.cast_le.mpr (rank_mul_le_right _ _)).trans hr'⟩
    rw [← Matrix.mul_sub]
    exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hr)

theorem Estimate.adjoint (h : Estimate g d z δ L X) :
    Estimate g d z δ L Xᴴ := by
  cases g with
  | rank => simpa only [Estimate,rank_conjTranspose] using h
  | frobenius => simpa only [Estimate,hs_adjoint] using h
  | separate =>
    obtain ⟨R,hr,hr'⟩ := h
    exact ⟨Rᴴ,by rwa [← conjTranspose_sub,l2_opNorm_conjTranspose],
      by rwa [rank_conjTranspose]⟩

theorem Estimate.mul_right (h : Estimate g d z δ L X) {A : Block ℂ n q} (ha : ‖A‖ ≤ 1) :
    Estimate g d z δ L (X*A) := by
  have hh := (h.adjoint.mul_left (show ‖Aᴴ‖ ≤ 1 from by rwa [l2_opNorm_conjTranspose])).adjoint
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using hh

end BoundaryDomains.Gauge
