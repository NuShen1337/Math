import Theoretical.Inverse.Moving.ScalarRoot
import Theoretical.Inverse.Moving.TangentError

/-! # Control of both spectral multipliers, including a zero eigenvalue -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem weighted_bend (ht : t ≤ 1) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) :
    w * L.bend t r w * w ≤ L.a/(L.a-L.c*L.γ)*(L.steep r)^2 := by
  have hd := sub_pos.mpr L.c_gamma
  have hr' := Set.Ioc_subset_Icc_self hr
  have hn := div_nonneg L.a_pos.le hd.le
  obtain ⟨hl,hu⟩ := L.quotient_bounds ht hr' hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) hn)
  have hk := div_le_div_of_nonneg_right (L.tangent_error ht hr hw)
    (sq_nonneg (L.gap t w-L.gap t r))
  rw [quotient,div_pow,bend]
  convert hk using 1 <;> ring

theorem steep_room (hr : r ∈ Set.Icc (0:ℝ) 1) :
    0 < L.a - 3*L.b*L.ratio r ∧ L.b*L.steep r < 1 := by
  have hk : 0 < L.a - 3*L.b*L.ratio r := by
    linarith only [mul_le_mul_of_nonneg_left (L.ratio_bounds hr).2 L.b_pos.le,
      L.b_gamma,L.a_large]
  refine ⟨hk,?_⟩
  rw [steep,← mul_div_assoc,div_lt_one (L.steep_base hr),c]
  linarith

theorem steep_comparison (hr : r ∈ Set.Icc (0:ℝ) 1) :
    L.a/(L.a-L.c*L.γ) * (1/(L.a-3*L.b*L.ratio r))^2 ≤ 7/5 := by
  have hx : 59/64 ≤ L.a-L.c*L.γ := by
    rw [c]; linarith [L.a_large,L.b_gamma]
  have hy : 57/64 ≤ L.a-3*L.b*L.ratio r := by
    linarith only [mul_le_mul_of_nonneg_left (L.ratio_bounds hr).2 L.b_pos.le,
      L.b_gamma,L.a_large]
  have hu : L.a ≤ 1 := sub_le_self _ L.b_pos.le
  refine (mul_le_mul (div_le_div₀ (by norm_num) hu (by norm_num : (0:ℝ) < 59/64) hx)
    (pow_le_pow_left₀ (one_div_nonneg.mpr (L.steep_room hr).1.le)
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 57/64) hy) 2)
        (sq_nonneg _) (by norm_num)).trans ?_
  norm_num

end BoundaryDomains.Clock.Curve
