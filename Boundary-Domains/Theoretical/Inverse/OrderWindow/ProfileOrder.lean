import Theoretical.Inverse.JointCosts.CostScale
import Theoretical.Inverse.IntegerLevels.WindowInterpolation

/-! # Size and parity of the prescribed profile -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem height_le_one (L : Curve) (hd : 0 < d) : L.heightCost d ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hd)))
    (neg_nonpos.mpr L.m_positive.le)

theorem depth_le_one (L : Curve) (k : ℕ) : L.depthCost k ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (neg_nonpos.mpr (add_nonneg L.m_positive.le zero_le_one))

theorem window_le_one (L : Curve) (hd : 0 < d) : L.window d ≤ 1 :=
  max_le (height_le_one L hd) (depth_le_one L _)

theorem window_even (h : L.window d < 1) : 2 ∣ d := by
  by_contra hn
  have hh := (le_max_right _ _).trans_lt h
  rw [Nat.factorization_eq_zero_of_not_dvd hn] at hh
  simp [Curve.depthCost] at hh

theorem profile_multiple (L : Curve) (d : ℕ) : L.profile (11*d) = L.window d := by
  rw [Curve.profile,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide)]

theorem profile_interval (L : Curve) (hd : 0 < d) : 0 < L.profile d ∧ L.profile d ≤ 1 := by
  by_cases h : 11 ∣ d
  · obtain ⟨d,rfl⟩ := h
    rw [profile_multiple]
    exact ⟨L.window_positive _,window_le_one _ (Nat.pos_of_mul_pos_left hd)⟩
  simp [Curve.profile,h]

theorem profile_small (hd : 0 < d) (ht : L.profile d < 1) :
    ∃ i, 0 < i ∧ d = 11*(2*i) := by
  have h : 11 ∣ d := by
    by_contra hn
    simp [Curve.profile,hn] at ht
  obtain ⟨j,rfl⟩ := h
  rw [profile_multiple] at ht
  obtain ⟨i,rfl⟩ := window_even ht
  exact ⟨i,by omega,rfl⟩

end BoundaryDomains.Joint
