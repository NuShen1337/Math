import Paper.Inverse.FiniteTrace.TraceLinearity

/-! # A rational interval center for a self-adjoint source value -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Tracial

variable {w : Ultrafilter ℕ} {ε : ℚ}

theorem rational_center {H : Product w} (hH : star H = H) (hε : 0 < ε) :
    ∃ t : ℚ, ‖tau w H - (t:ℂ)‖ < (ε:ℝ)/3 := by
  have hx : star (tau w H) = tau w H := (tau_adjoint w H).symm.trans (congrArg (tau w) hH)
  have he : ((tau w H).re : ℂ) = tau w H := by
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im hx
      simp only [Complex.star_def,Complex.conj_im] at hi
      rw [Complex.ofReal_im]
      linarith
  obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn
    (show (tau w H).re < (tau w H).re + (ε:ℝ)/3 from lt_add_of_pos_right _ (by positivity))
  refine ⟨t,?_⟩
  rw [← he,← Complex.ofReal_ratCast,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_neg (sub_neg.mpr h₁)]
  linarith

end BoundaryDomains.Moment
