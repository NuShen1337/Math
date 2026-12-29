import Theoretical.Inverse.MixedMoments.SpectralRotation
import Statement.Inverse.MixedMoments.MomentData

/-! # Telescoping along the cyclic permutation and its norm estimate -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Forms Finset

open scoped Matrix Matrix.Norms.L2Operator

variable {d N : ℕ} {H B : Square d} {μ : ℂ}

theorem power_conj (W : Frame d) (j : ℕ) : (W.val)^j * (star W.val)^j = 1 := by
  rw [← star_pow]
  exact (W^j).property.2

theorem power_conj_norm (W : Frame d) (j : ℕ) (H : Square d) :
    ‖(W.val)^j * H * (star W.val)^j‖ = ‖H‖ := by
  change ‖(W^j).val * H * ((star W)^j).val‖ = ‖H‖
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem orbit_hermitian (hH : H.IsHermitian) (W : Square d) (N : ℕ) :
    (orbit N H W).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint,isSelfAdjoint_iff,orbit]
  simp only [star_smul,star_inv₀,star_natCast,star_sum,star_mul,star_pow,star_star,
    (show star H = H from hH),mul_assoc]

theorem orbit_norm (H : Square d) (W : Frame d) (hN : 0 < N) :
    ‖orbit N H W.val‖ ≤ ‖H‖ := by
  rw [orbit,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  simp [power_conj_norm W]

theorem orbit_center (W : Frame d) (hN : 0 < N)
    (hw : W.val * B * star W.val - B = H - μ • (1:Square d)) :
    orbit N H W.val - μ • (1:Square d) =
      (N:ℂ)⁻¹ • (W.val^N*B*(star W.val)^N - B) := by
  let u (j : ℕ) := W.val^j * B * (star W.val)^j
  have hi (j : ℕ) :
      u (j+1) - u j = W.val^j * H * (star W.val)^j - μ • (1:Square d) := by
    calc
      _ = W.val^j * (W.val * B * star W.val - B) * (star W.val)^j := by
        simp only [u,pow_succ W.val,pow_succ' (star W.val),mul_sub,sub_mul,mul_assoc]
      _ = _ := by
        rw [hw,mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,power_conj W]
  have he := sum_range_sub u N
  simp only [hi,sum_sub_distrib,sum_const,card_range] at he
  have h0 : u 0 = B := by simp [u]
  rw [h0] at he
  rw [orbit,show W.val^N*B*(star W.val)^N - B = _ from he.symm,smul_sub,
    ← Nat.cast_smul_eq_nsmul ℂ N,inv_smul_smul₀ (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0)]

theorem uniform_orbit [NeZero d] (hH : H.IsHermitian) (hN : 0 < N) :
    ∃ W : Frame d, ‖orbit N H W.val - (H.trace/d) • (1:Square d)‖ ≤ 4*‖H‖ / N := by
  obtain ⟨W,B,hb,hw⟩ := centered_rotation hH
  refine ⟨W,?_⟩
  rw [orbit_center W hN hw,norm_smul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [power_conj_norm W]
  linarith

end BoundaryDomains.Moment
