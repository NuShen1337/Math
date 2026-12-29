import Statement.Inverse.Interpolation.ExactInputs
import Theoretical.Inverse.MovingForms.MovingFactors
import Theoretical.Inverse.IntegerLevels.WindowInterpolation

/-! # Realizing each scalar as the defect of a unit complex number -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem phase_unit (hx : x ∈ Set.Icc (0:ℝ) 1) :
    star (phaseAt x)*phaseAt x = 1 := by
  have he := Real.sq_sqrt (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
  apply Complex.ext <;> simp [phaseAt,Complex.mul_re,Complex.mul_im] <;> nlinarith

theorem phase_defect (x : ℝ) :
    (1/4:ℂ)*(2-phaseAt x-star (phaseAt x)) = x := by
  apply Complex.ext <;> simp [phaseAt,Complex.mul_re,Complex.mul_im]
  ring

theorem radius_mem (hx : x ∈ Set.Icc (0:ℝ) 1) : L.radius x ∈ Set.Icc (0:ℝ) 1 := by
  have hs := (L.site_spec hx).1
  exact ⟨Real.rpow_nonneg hs.1 _,Real.rpow_le_one hs.1 hs.2 (by positivity)⟩

theorem radius_p (hx : x ∈ Set.Icc (0:ℝ) 1) : L.radius x ^ L.p = L.site x :=
  Real.rpow_inv_natCast_pow (L.site_spec hx).1.1 (L.hq.trans L.hp).ne'

theorem radius_q (hx : x ∈ Set.Icc (0:ℝ) 1) : L.radius x ^ L.q = (L.site x)^L.δ := by
  rw [← L.fractional_power (L.radius_mem hx).1,L.radius_p hx]

theorem scalar_unitary {z : Fin d → ℂ} (h : ∀ i, star (z i)*z i = 1) :
    diagonal z ∈ unitary (Square d) := by
  rw [Unitary.mem_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
    diagonal_mul_diagonal,← diagonal_one,diagonal_eq_diagonal_iff,diagonal_eq_diagonal_iff]
  exact ⟨h,fun i => (mul_comm ..).trans (h i)⟩

theorem phases_unitary {v : Fin d → ℝ} (h : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    L.inputPhases v ∈ unitary (Square d) :=
  scalar_unitary fun i => phase_unit (L.radius_mem (h i))

end BoundaryDomains.Clock.Curve
