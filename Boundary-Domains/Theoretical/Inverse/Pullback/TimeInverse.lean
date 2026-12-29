import Statement.Inverse.Pullback.SplitData
import Theoretical.Inverse.Pullback.EnergyBound

/-! # Removing the clock factor without a spectral gap estimate -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Law.no_fixed (h : Law D s r W) (e : A=(s:ℂ) • (W.H*A)) : A=0 := by
  apply energy_zero D
  by_contra hn
  have hp := lt_of_le_of_ne (h.metric.pos A) (Ne.symm hn)
  have hf : s^2 < 1 := by nlinarith [h.discount,h.small]
  have hb := h.size.2 A
  rw [one_mul] at hb
  have hc := mul_lt_mul_of_pos_right hf hp
  have ht : energy D A = s^2 * energy D (W.H*A) := by
    conv => lhs; rw [e,h.metric.energy_scale]
  linarith only [hc,ht,mul_le_mul_of_nonneg_left hb (sq_nonneg s)]

theorem Law.remove (h : Law D s r W) (e : D.Close x A ((s:ℂ) • (W.H*A))) :
    D.rk A ≤ x := by
  let P := D.rs (A-(s:ℂ) • (W.H*A))
  have he : (A-(s:ℂ) • (W.H*A))*(1-P)=0 := cut_zero (D.fixed _)
  rw [sub_mul,smul_mul_assoc,mul_assoc,sub_eq_zero] at he
  have hz := h.no_fixed he
  rw [mul_sub,mul_one,sub_eq_zero] at hz
  exact (D.rank_le (D.proj _) hz.symm).trans e

theorem Law.cancel (h : Law D s r W)
    (e : D.Close x ((s:ℂ) • A) ((s:ℂ) • B)) : D.Close x A B := by
  have he := e.scale (s:ℂ)⁻¹
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast h.discount.ne'
  simpa only [inv_smul_smul₀ hn] using he

end BoundaryDomains.Controller
