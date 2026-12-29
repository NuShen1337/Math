import Statement.Inverse.Estimates.LocalData
import Theoretical.Inverse.Estimates.GaugeAlgebra

/-! # Linear rank and quadratic mean-square bookkeeping -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q l k r : ℕ} {z : ℝ} {a : Allowance}
    {X Y Z : Block ℂ m n} {U V : Block ℂ n p}

theorem Allowance.mono (a : Allowance) (h : k ≤ l) : a.charge k ≤ a.charge l := by
  cases ha : a.method <;> simp only [charge,ha]
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) a.valid
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _)
      a.valid

theorem small.weaken (h : small a k X) (he : k ≤ l) : small a l X := by
  have hc := a.mono he
  cases ha : a.method <;> simp only [small,Allowance.charge,ha] at h hc ⊢
  · obtain ⟨R,hR,hr⟩ := h
    exact ⟨R,hR.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) a.nonnegative),hr.trans hc⟩
  · exact h.trans hc

theorem small_zero (a : Allowance) (k m n : ℕ) : small a k (0 : Block ℂ m n) := by
  cases ha : a.method <;> simp only [small,ha]
  · refine ⟨0,?_,?_⟩
    · simpa using mul_nonneg (Nat.cast_nonneg k) a.nonnegative
    · simpa using mul_nonneg (Nat.cast_nonneg k) a.valid
  · simpa [Bounds.energy,Bounds.pair] using mul_nonneg (sq_nonneg (k:ℝ)) a.valid

theorem small.add (h : small a k X) (h' : small a l Y) : small a (k+l) (X+Y) := by
  cases ha : a.method <;> simp only [small,ha,Nat.cast_add] at h h' ⊢
  · obtain ⟨R,hR,hr⟩ := h
    obtain ⟨T,hT,ht⟩ := h'
    refine ⟨R+T,?_,?_⟩
    · rw [show X+Y-(R+T) = (X-R)+(Y-T) by abel,add_mul]
      exact (norm_add_le _ _).trans (add_le_add hR hT)
    · have hb := Nat.cast_le (α := ℝ) |>.mpr (rank_add_bound R T)
      rw [Nat.cast_add] at hb
      rw [add_mul]
      exact hb.trans (add_le_add hr ht)
  · exact hs_add_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) a.valid h h'

theorem small.scale (h : small a k X) {c : ℂ} (hc : ‖c‖ ≤ 1) : small a k (c • X) := by
  cases ha : a.method <;> simp only [small,ha] at h ⊢
  · obtain ⟨R,hR,hr⟩ := h
    refine ⟨c • R,?_,(Nat.cast_le.mpr (scalar_rank c R)).trans hr⟩
    rw [← smul_sub,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hR
  · rw [hs_scalar]
    exact (mul_le_of_le_one_left (energy_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)).trans h

theorem small.neg (h : small a k X) : small a k (-X) := by
  simpa using h.scale (c := -1) (by norm_num)

end BoundaryDomains.Gauge
