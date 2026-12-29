import Statement.Foundations.Experiments.Model
import Mathlib.Algebra.BigOperators.Fin

/-! # Two rational planes and the singular subspace selected strictly above a tolerance -/

noncomputable section
namespace BoundaryDomains.SpectralExample

open Matrix
open scoped Matrix

variable {x : Fin 4 → ℂ} {r : ℝ}

def firstPlane : Square 4 :=
  Matrix.of ![![(1:ℂ),0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0]]

def secondPlane : Square 4 :=
  Matrix.of ![![(3:ℂ)/5,-1/5,2/5,-1/5],![-1/5,2/5,1/5,2/5],
    ![2/5,1/5,3/5,1/5],![-1/5,2/5,1/5,2/5]]

/-- The span of the right singular eigenspaces of M with singular value above z. -/
def removed (M : Square 4) (z : ℝ) : Submodule ℂ (Fin 4 → ℂ) :=
  Submodule.span ℂ {v | ∃ r : ℝ, z^2 < r ∧ (Mᴴ*M) *ᵥ v = (r:ℂ) • v}

def leading : ℝ := (5+Real.sqrt 5)/10

def ratio : ℂ := 3-5*(leading:ℂ)

end BoundaryDomains.SpectralExample
