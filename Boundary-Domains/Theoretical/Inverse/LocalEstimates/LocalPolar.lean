import Theoretical.Inverse.LocalEstimates.ErrorSums
import Theoretical.Inverse.LocalEstimates.ErrorProducts
import Theoretical.Inverse.Estimates.GaugePolar

/-! # The same unitary works for every occurrence and every loss -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q l k r : ℕ} {z : ℝ} {a : Allowance}
    {X Y Z : Block ℂ m n} {U V : Block ℂ n p}

theorem local_polar (A : Square m) :
    ∃ U : Forms.Frame m, ∀ (a : Allowance) (k : ℕ), Near a k (Aᴴ*A) 1 → Near a k A U.val := by
  obtain ⟨U,R,hr,he⟩ := polar_factors A
  refine ⟨U,fun a k h => ?_⟩
  rw [Near,he]
  exact (small.left h (unitary_bound U)).right hr

theorem scalar_cost (h : Near a k X Y) {c : ℂ} (hl : 1 ≤ l) (hc : ‖c‖ ≤ l) :
    Near a (l*k) (c • X) (c • Y) := by
  rw [Near,← smul_sub]
  have h0 : small a k (X-Y) := h
  cases ha : a.method <;> simp only [small,ha,Nat.cast_mul] at h0 ⊢
  · obtain ⟨R,hR,hr⟩ := h0
    refine ⟨c • R,?_,?_⟩
    · rw [← smul_sub,norm_smul,mul_assoc]
      exact mul_le_mul hc hR (norm_nonneg _) (Nat.cast_nonneg _)
    · apply (Nat.cast_le.mpr (scalar_rank c R)).trans
      exact hr.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hl : (1:ℝ) ≤ l)) a.valid)
  · rw [hs_scalar,mul_pow,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _) h0 (energy_nonneg _) (sq_nonneg _)

theorem half_norm : ‖(2:ℂ)⁻¹‖ ≤ 1 := by
  norm_num

theorem contraction {X : Block ℂ m n} (h : ‖X‖ ≤ 1) (hu : ‖U‖ ≤ 1) :
    ‖X*U‖ ≤ 1 := by
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans hu)

end BoundaryDomains.Gauge
