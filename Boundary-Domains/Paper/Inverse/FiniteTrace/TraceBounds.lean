import Paper.Inverse.FiniteTrace.TraceLinearity
import Statement.Inverse.FiniteTrace.FactorDataII

/-! # Hilbert–Schmidt estimates on the represented product -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem energy_limit (w : Ultrafilter ℕ) (A : SeqMat) :
    Tendsto (fun n => hsSquare (A.val n)) (w : Filter ℕ)
      (𝓝 (squareTwo (tau w) (quotient w A))) := by
  exact trace_square_limit w A

theorem trace_dominated (w : Ultrafilter ℕ) (X : Product w) :
    ‖tau w X‖^2 ≤ squareTwo (tau w) X := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  exact le_of_tendsto_of_tendsto' ((tau_limit w A).norm.pow 2) (energy_limit w A)
    fun _ => mean_bound _

theorem square_adjoint (w : Ultrafilter ℕ) (X : Product w) :
    squareTwo (tau w) (star X) = squareTwo (tau w) X := by
  rw [squareTwo,squareTwo,star_star,tau_cyclic]

end BoundaryDomains.Tracial
