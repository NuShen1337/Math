import Theoretical.Inverse.Estimates.GaugeAlgebra
import Theoretical.Foundations.Costs.CountRules

/-! # Projection rank in the three estimates -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q : ℕ} {z δ L M : ℝ} {g : Kind} {X Y : Block ℂ m n}

variable {P : Square n}

theorem rank_gap (hp : IsProjection P) (Y : Square n) :
    (P.rank:ℝ) ≤ (Y.rank:ℝ) + energy (P-Y) := by
  by_contra! h
  let b := (P.rank:ℝ) - Y.rank
  have h₀ := energy_nonneg (P-Y)
  have hb : 0 < b := by unfold b; linarith
  have hl : Real.sqrt (energy (P-Y) / b) < 1 := by
    rw [Real.sqrt_lt (by positivity) (by norm_num),one_pow,div_lt_one hb]
    unfold b
    linarith
  obtain ⟨z,hz,hz'⟩ := exists_between hl
  have hz₀ := (Real.sqrt_nonneg _).trans hz.le
  have he : energy (P-Y) < z^2*b :=
    (div_lt_iff₀ hb).mp ((Real.sqrt_lt (by positivity) hz₀).mp hz)
  obtain ⟨R,hR,hr⟩ := spectral_cut (P-Y) hz₀
  have hc : P.rank ≤ Y.rank + badCount (P-Y) z := by
    have ht : ‖P-(Y+R)‖ < 1 := by rw [← sub_sub]; exact hR.trans_lt hz'
    exact (hp.rank_of_close ht).trans ((rank_add_bound _ _).trans (Nat.add_le_add_left hr _))
  have hc' : b ≤ (badCount (P-Y) z:ℝ) := by
    unfold b
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast hc
  have hh : (badCount (P-Y) z:ℝ) * z^2 ≤ energy (P-Y) := badCount_trace (P-Y) z
  exact (not_lt_of_ge (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hc' (sq_nonneg _))
    hh)) he

theorem projection (hp : IsProjection P) (Y : Square n)
    (h : Estimate g d z δ L (P-Y)) (hlt : g = .separate → L*z < 1) :
    (P.rank:ℝ) ≤ (Y.rank:ℝ) + weight g d z δ L := by
  cases g with
  | rank =>
    have hc := rank_add_bound Y (P-Y)
    rw [add_sub_cancel] at hc
    exact (show (P.rank:ℝ) ≤ (Y.rank:ℝ)+((P-Y).rank:ℝ) by exact_mod_cast hc).trans
      (add_le_add_right h _)
  | frobenius => exact (rank_gap hp Y).trans (add_le_add_right h _)
  | separate =>
    obtain ⟨R,hR,hr⟩ := h
    have hc : ‖P-(Y+R)‖ < 1 := by rw [← sub_sub]; exact hR.trans_lt (hlt rfl)
    have hm := (hp.rank_of_close hc).trans (rank_add_bound _ _)
    exact (show (P.rank:ℝ) ≤ (Y.rank:ℝ)+(R.rank:ℝ) by exact_mod_cast hm).trans
      (add_le_add_right hr _)

end BoundaryDomains.Gauge
