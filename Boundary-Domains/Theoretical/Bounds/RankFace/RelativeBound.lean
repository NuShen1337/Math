import Theoretical.Bounds.RankFace.BoxMinimum
import Theoretical.Bounds.MetricCuts.MetricTail

/-! # A Hermitian perturbation supported inside a positive matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

theorem commute_diff (X : Square d) (L : ℝ) : Commute X (L • (1 : Square d)-X) := by
  show X*(L • (1 : Square d)-X) = (L • (1 : Square d)-X)*X
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem positive_square_le (hx : 0 ≤ X) (hu : X ≤ L • (1 : Square d)) : X*X ≤ L • X := by
  have h := Commute.mul_nonneg hx (sub_nonneg.mpr hu) (commute_diff X L)
  rwa [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,sub_nonneg] at h

theorem bound_sandwich (hx : 0 ≤ X) (hu : X ≤ L • (1 : Square d))
    (h : Yᴴ = Y) : X*Y*X ≤ (‖Y‖ * L) • X := by
  have hY : Y ≤ ‖Y‖ • (1 : Square d) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact IsSelfAdjoint.le_algebraMap_norm_self Y h
  have hh := Flow.compress_le hY X
  rw [hx.posSemidef.isHermitian.eq,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hh
  rw [mul_smul]
  exact hh.trans (smul_le_smul_of_nonneg_left (positive_square_le hx hu) (norm_nonneg _))

theorem bound_perturb (hx : 0 ≤ X) (hu : X ≤ L • (1 : Square d))
    (h : Yᴴ = Y) (ht : 0 ≤ t) (hs : t * (‖Y‖ * L) ≤ 1) :
    t • (X*Y*X) ≤ X ∧ -(t • (X*Y*X)) ≤ X := by
  constructor
  · apply (smul_le_smul_of_nonneg_left (bound_sandwich hx hu h) ht).trans
    rw [smul_smul]
    simpa only [one_smul] using smul_le_smul_of_nonneg_right hs hx
  rw [← smul_neg,← Matrix.neg_mul,← Matrix.mul_neg]
  have h' : (-Y)ᴴ = -Y := by rw [conjTranspose_neg,h]
  apply (smul_le_smul_of_nonneg_left (bound_sandwich hx hu h') ht).trans
  rw [smul_smul,norm_neg]
  simpa only [one_smul] using smul_le_smul_of_nonneg_right hs hx

end BoundaryDomains.Bounds.Budget
