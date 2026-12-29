import Statement.Foundations.SpectralExample.RationalPlanes
import Mathlib.Tactic.FinCases

/-! # Direct coordinates for the two projections and their compression -/

noncomputable section
namespace BoundaryDomains.SpectralExample

open Matrix
open scoped Matrix

variable {x : Fin 4 → ℂ} {r : ℝ}

theorem first_projection : IsProjection firstPlane ∧
    ∀ i j, Coeff.rational.admits (firstPlane i j) := by
  constructor
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [firstPlane,Matrix.mul_apply,Fin.sum_univ_four]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | (refine ⟨0,?_⟩; norm_num [firstPlane]; done) | (refine ⟨1,?_⟩; norm_num [firstPlane])

theorem second_hermitian : secondPlaneᴴ = secondPlane := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [secondPlane]

theorem second_square : secondPlane * secondPlane = secondPlane := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [secondPlane,Matrix.mul_apply,Fin.sum_univ_four]

theorem second_projection : IsProjection secondPlane ∧
    ∀ i j, Coeff.rational.admits (secondPlane i j) := by
  refine ⟨⟨second_hermitian,second_square⟩,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | (refine ⟨2/5,?_⟩; norm_num [secondPlane]; done)
          | (refine ⟨-1/5,?_⟩; norm_num [secondPlane]; done)
          | (refine ⟨1/5,?_⟩; norm_num [secondPlane]; done)
          | (refine ⟨3/5,?_⟩; norm_num [secondPlane])

theorem compressed (x : Fin 4 → ℂ) :
    ((secondPlane*firstPlane)ᴴ*(secondPlane*firstPlane)) *ᵥ x =
      ![3/5*x 0 + -1/5*x 1,-1/5*x 0 + 2/5*x 1,0,0] := by
  rw [conjTranspose_mul,first_projection.1.hermitian,second_hermitian,Matrix.mul_assoc,
    ← Matrix.mul_assoc secondPlane,second_square]
  ext i
  fin_cases i <;>
    norm_num [Matrix.mulVec,dotProduct,firstPlane,secondPlane,Fin.sum_univ_four,Matrix.mul_apply]

end BoundaryDomains.SpectralExample
