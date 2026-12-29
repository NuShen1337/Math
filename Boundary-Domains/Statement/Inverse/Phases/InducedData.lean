import Statement.Inverse.Phases.PeriodData

/-! # Flattening the three pairs of short-period blocks -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable [Fintype K]

def central (w : Kˣ) : (SixRows (Blocks w))ˣ :=
  Units.map (algebraMap K (SixRows (Blocks w))).toMonoidHom w

def flatten (w : Kˣ) : SixRows (Blocks w) ≃ₐ[K] Matrix (Positions w) (Positions w) K :=
  (compAlgEquiv (Fin 3) (Fin 2) (Blocks w) K).trans
    (compAlgEquiv (Fin 3 × Fin 2) (Circle w) K K)

def action (w : Kˣ) : (SixRows (Blocks w))ˣ →*
    ((Positions w → K) ≃ₗ[K] (Positions w → K)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Positions w → K)).toMonoidHom.comp
    (Units.map ((flatten w).trans Matrix.toLinAlgEquiv').toMonoidHom)

end BoundaryDomains.Phase
