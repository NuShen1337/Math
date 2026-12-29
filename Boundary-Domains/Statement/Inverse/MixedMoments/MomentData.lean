import Statement.Inverse.Programs.ProgramData

/-! # The orbit mean and the moment equation -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]

def orbit (N : ℕ) (H W : R) : R :=
  ((N:ℂ)⁻¹) • ∑ j ∈ Finset.range N, W^j * H * (star W)^j

def residual (N : ℕ) (t ε : ℚ) (H W V : R) : R :=
  orbit N H W - (t:ℂ) • (1:R) - ((ε:ℂ)/2) • (V + star V)

end BoundaryDomains.Moment
