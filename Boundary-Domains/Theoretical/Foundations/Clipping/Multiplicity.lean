import Theoretical.Foundations.Clipping.ParallelValues

/-! # Scaling the strict and limiting values by a natural number -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

variable [Fintype V]

theorem envelope_repeat (F : Coeff) (G : SimpleGraph V) (k : ℕ) (hz : 0 ≤ z) :
    envelope F (repeatGraph G k).Adj z = k * envelope F G.Adj z := by
  apply le_antisymm
  · apply envelope_le hz
    intro d hd P hp
    rw [sum_score]
    exact (sum_le_sum (s := univ) (fun i _ => (restrict_fits hp i).le_envelope hd)).trans_eq
      (by simp)
  · by_cases hk : k = 0
    · subst k
      rw [Nat.cast_zero,zero_mul]
      exact (score_nonneg _).trans ((fits_zero _ _ 1 hz).le_envelope Nat.one_pos)
    have h : 0 < (k:ℝ) := by positivity
    rw [mul_comm,← le_div_iff₀ h]
    apply envelope_le hz
    intro d hd P hp
    rw [le_div_iff₀ h,mul_comm,← repeat_score]
    exact (repeat_fits hp k).le_envelope hd

theorem strict_repeat (F : Coeff) (G : SimpleGraph V) (k : ℕ) :
    strict F (repeatGraph G k).Adj = k * strict F G.Adj :=
  envelope_repeat F G k le_rfl

theorem soft_repeat (F : Coeff) (G : SimpleGraph V) (k : ℕ) :
    soft F (repeatGraph G k).Adj = k * soft F G.Adj := by
  apply le_antisymm
  · by_cases hk : k = 0
    · have h := soft_le_envelope F (repeatGraph G k).Adj zero_lt_one
      rw [envelope_repeat _ _ _ zero_le_one,hk,Nat.cast_zero,zero_mul] at h
      subst k
      simpa using h
    have h : 0 < (k:ℝ) := by positivity
    rw [mul_comm,← div_le_iff₀ h]
    apply le_soft
    intro w hw
    rw [div_le_iff₀ h,mul_comm,← envelope_repeat F G k hw.le]
    exact soft_le_envelope _ _ hw
  · apply le_soft
    intro w hw
    rw [envelope_repeat _ _ _ hw.le]
    exact mul_le_mul_of_nonneg_left (soft_le_envelope _ _ hw) (by positivity)

end BoundaryDomains.Clip
