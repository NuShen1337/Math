import Theoretical.Inverse.MixedMoments.AverageOrbit
import Theoretical.Inverse.MixedMoments.RealUnitary
import Theoretical.Inverse.Programs.ProgramEval

/-! # Uniform orbit length and exact finite moment writers -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Forms

open scoped Matrix Matrix.Norms.L2Operator

variable {d N : ℕ} {H : Square d} {t ε : ℚ}

theorem pos_norm (hε : 0 < ε) : ‖(ε:ℂ)‖ = (ε:ℝ) := by
  rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem finite_writer [NeZero d] (hH : H.IsHermitian) (hε : 0 < ε)
    (hN : 0 < N) (h : 4*‖H‖ / N ≤ (ε:ℝ)/3)
    (ht : ‖H.trace/d - (t:ℂ)‖ ≤ 2*(ε:ℝ)/3) :
    ∃ W V : Frame d, residual N t ε H W.val V.val = 0 := by
  obtain ⟨W,hw⟩ := uniform_orbit hH hN
  let Y := orbit N H W.val - (t:ℂ) • (1:Square d)
  have hy : ‖Y‖ ≤ (ε:ℝ) := by
    have he : Y = (orbit N H W.val - (H.trace/d) • (1:Square d)) +
        (H.trace/d - (t:ℂ)) • (1:Square d) := by unfold Y; rw [sub_smul]; abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_one,mul_one]
    linarith
  have hs : ((ε:ℂ)⁻¹ • Y).IsHermitian := by
    rw [isHermitian_iff_isSelfAdjoint,isSelfAdjoint_iff]
    simp only [Y,star_smul,star_inv₀,star_ratCast,star_sub,star_one,
      (show star (orbit N H W.val) = orbit N H W.val from orbit_hermitian hH W.val N)]
  have hd : ‖(ε:ℂ)⁻¹ • Y‖ ≤ 1 := by
    rw [norm_smul,norm_inv,pos_norm hε,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hy
  obtain ⟨V,hv⟩ := real_unitary hs hd
  refine ⟨W,V,?_⟩
  have he : (ε:ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  rw [residual,hv,smul_smul,smul_smul,div_mul_cancel₀ _ (by norm_num),mul_inv_cancel₀ he,
    one_smul]
  exact sub_self _

theorem uniform_length (b : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ℝ, x ≤ b → 4*x / N ≤ (ε:ℝ)/3 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (4*b / ((ε:ℝ)/3)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  refine ⟨N,by exact_mod_cast h₁,fun x hx => ?_⟩
  rw [div_le_iff₀ h₁]
  rw [div_lt_iff₀ (by positivity)] at h₂
  linarith

end BoundaryDomains.Moment
