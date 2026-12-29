import Theoretical.Inverse.ExactClock.ScalarPhase
import Theoretical.Inverse.Switches.SwitchInputs

/-! # The two clock readings agree with the scalar interpolation -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

open Program

variable {v : Fin d → ℝ}

theorem lines_sub (u v : Fin d → ℝ) :
    lines u - lines v = lines (fun i => u i-v i) := by
  simp [lines,diagonal_sub]

theorem phases_defect (v : Fin d → ℝ) :
    defect (L.inputPhases v) = lines (L.radius ∘ v) := by
  rw [defect,inputPhases,diagonal_conjTranspose,← diagonal_one,← diagonal_smul,
    diagonal_sub,diagonal_sub,← diagonal_smul,lines,diagonal_eq_diagonal_iff]
  intro i
  simpa only [Pi.smul_apply,Pi.star_apply,smul_eq_mul,mul_one,Function.comp_apply]
    using phase_defect (L.radius (v i))

theorem lines_power (u : Fin d → ℝ) (p : ℕ) :
    lines u ^ p = lines (fun i => u i ^ p) := by simp [lines,diagonal_pow]

theorem read_phases (h : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    reading L.p L.q (defect (L.inputPhases v)) (defect (-1)) = lines v := by
  rw [L.phases_defect,gate_on,reading,Matrix.mul_one,lines_power,lines_power]
  simp only [lines,diagonal_mul_diagonal,← diagonal_smul,diagonal_add,
    diagonal_eq_diagonal_iff,Pi.smul_apply,Function.comp_apply]
  intro i
  rw [L.radius_p (h i),L.radius_q (h i)]
  have he := congrArg Complex.ofReal (L.site_spec (h i)).2
  simpa only [arc,pow_two,a,b,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.real_smul] using he

theorem follow_phases (h : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    nextReading L.p L.q (defect (L.inputPhases v)) (defect (-1)) = lines (L.slow ∘ v) := by
  rw [nextReading,L.read_phases h,L.phases_defect,lines_power]
  simp only [lines,← diagonal_smul,diagonal_sub,diagonal_eq_diagonal_iff,
    Pi.smul_apply,Function.comp_apply]
  intro i
  rw [L.radius_p (h i)]
  simp [slow,c,b,Complex.real_smul]

end BoundaryDomains.Clock.Curve
