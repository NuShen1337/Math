import Theoretical.Foundations.GroupActions.LogDet

/-! # A finite descent step in the space of Hermitian forms -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

theorem resolve_posDef (U : Frame d) {a : Fin d → ℝ} (ha : ∀ k, 0 < a k) :
    (resolve U a).PosDef := by
  have hd : (diagonal fun k => (a k : ℂ)).PosDef :=
    PosDef.diagonal (fun k => (RCLike.ofReal_pos (K := ℂ)).2 (ha k))
  have hu : IsUnit (U : Sq d) := ⟨⟨U.val,U.valᴴ,frame_back U,frame_cancel U⟩,rfl⟩
  have hp := hd.conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit ((isUnit_conjTranspose _).mpr hu))
  rw [conjTranspose_conjTranspose] at hp
  exact hp

theorem resolve_scale (U : Frame d) (r : ℝ) (a : Fin d → ℝ) :
    r • resolve U a = resolve U (fun k => r * a k) := by
  rw [← resolve_mul,resolve_const,smul_mul_assoc,Matrix.one_mul]
  ext i j
  exact Complex.real_smul

theorem lower_log {t : ℝ} (ht : -1/2 ≤ t) : t - 2*t^2 ≤ Real.log (1+t) := by
  have hh : 0 < 1+t := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv] at h
  have hq : (1+t)⁻¹ ≤ 1-t+2*t^2 := by
    rw [inv_le_iff_one_le_mul₀ hh]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*t by linarith)]
  linarith

theorem stepForm_bound [NeZero d] {H : Sq d} (hH : H.IsHermitian) (hb : ‖H‖ ≤ 2) :
    (stepForm H).PosDef ∧ H.trace.re / 8 - trSquare H/32 ≤ logDet (stepForm H) := by
  let U := hH.eigenvectorUnitary
  let a := hH.eigenvalues
  have ha : H = resolve U a := hH.spectral_theorem
  have hl (k : Fin d) : -1/2 ≤ (1/8)*a k := by
    have hk : ‖a k‖ ≤ 2 :=
      (spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real k)).trans hb
    rw [Real.norm_eq_abs,abs_le] at hk
    linarith
  rw [ha,stepForm,resolve_scale,← resolve_one U,resolve_add]
  have hp (k : Fin d) : 0 < 1+1/8*a k := by linarith [hl k]
  refine ⟨resolve_posDef U hp,?_⟩
  rw [resolve_logDet U hp,resolve_trace,trSquare,resolve_mul,resolve_trace,
    Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  linarith [lower_log (hl k)]

theorem loss_drop [NeZero d] {H B C : Sq d} (hH : H.IsHermitian) (hb : ‖H‖ ≤ 2)
    (hB : B.PosDef) (hC : C.PosDef)
    (hp : (H*(offset B+offset C)).trace.re = trSquare H) :
    pairLoss (stepForm H) B + pairLoss (stepForm H) C + trSquare H/32 ≤
      pairLoss 1 B + pairLoss 1 C := by
  obtain ⟨hd,hl⟩ := stepForm_bound hH hb
  have calcStep (X : Sq d) (hx : X.PosDef) :
      logDet (stepForm H+X) - logDet (1+X) ≤ (H*(1+X)⁻¹).trace.re/8 := by
    have h := logDet_tangent (PosDef.one.add hx) (hd.add hx)
    have he : stepForm H + X - (1+X) = (1/8 : ℝ) • H := by unfold stepForm; abel
    rw [he,smul_mul_assoc,trace_smul,Complex.smul_re,smul_eq_mul] at h
    linarith
  simp only [offset,mul_add,mul_sub,Matrix.mul_one,trace_add,trace_sub,Complex.add_re,
    Complex.sub_re] at hp
  unfold pairLoss
  rw [logDet_one]
  linarith [calcStep B hB,calcStep C hC]

end BoundaryDomains.Forms
