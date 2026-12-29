import Theoretical.Inverse.OrderWindow.ProfileOrder

/-! # Halving an even order costs a bounded factor -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem after_doubling (ha : 0 < a) (hx : 0 < s) (hy : 0 < t) (h : t ≤ 2*s) :
    s^(-a) ≤ 2^a * t^(-a) := by
  have hh := Real.rpow_le_rpow_of_nonpos hy h (neg_nonpos.mpr ha.le)
  rw [Real.mul_rpow (by norm_num) hx.le,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← div_eq_inv_mul] at hh
  exact (div_le_iff₀' (by positivity)).mp hh

theorem window_halved (L : Curve) (hd : 0 < d) :
    L.window d ≤ 2^(L.m+1)*L.window (2*d) := by
  have hm := L.m_positive
  have hc : (2:ℝ)^L.m ≤ 2^(L.m+1) := Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (by linarith)
  rw [Curve.window,Curve.window,mul_max_of_nonneg _ _ (by positivity)]
  apply max_le_max
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc (L.height_positive _).le)
    apply after_doubling hm (one_log hd) (one_log (by positivity))
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    have hl : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply after_doubling (show 0 < L.m+1 by positivity) (by positivity) (by positivity)
  rw [Nat.factorization_mul (by decide) hd.ne',Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,Nat.cast_add,Nat.cast_one]
  linarith [Nat.cast_nonneg (α:=ℝ) (d.factorization 2)]

end BoundaryDomains.Joint
