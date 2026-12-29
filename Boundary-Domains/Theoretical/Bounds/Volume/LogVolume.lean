import Theoretical.Bounds.Volume.Jacobi
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The real logarithmic volume derivative at a positive matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable {A : ℝ → Square d} {H : Square d} {t : ℝ}

theorem log_det_deriv (h : HasDerivAt A H t) (hp : (A t).PosDef) :
    HasDerivAt (fun s => Real.log ‖(A s).det‖) ((A t)⁻¹ * H).trace.re t := by
  have hd := hp.det_pos
  have hu : IsUnit (A t).det := isUnit_iff_ne_zero.mpr hd.ne'
  have hs : (A t).det ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp hd).1)
  have hc := (jacobi h hu).clog_real hs
  rw [mul_div_cancel_left₀ _ hd.ne'] at hc
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.log_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc

theorem log_inv (A : Square d) : Real.log ‖A⁻¹.det‖ = -Real.log ‖A.det‖ := by
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,Real.log_inv]

end BoundaryDomains.Bounds.Flow
