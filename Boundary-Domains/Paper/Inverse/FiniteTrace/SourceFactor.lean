import Paper.Inverse.FiniteTrace.CompleteBall
import Theoretical.Inverse.TraceRange.TraceSmall
import Paper.Inverse.TraceAlgebra.DiffuseTrace

/-! # The fixed tracial product as a finite factor with diffuse trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem fixed_factor (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    FiniteFactor (tau w) := by
  exact ⟨scalar_star w,scalar_limit hw,tau_add w,tau_linear w,tau_adjoint w,
    tau_cyclic w,positive_trace w,faithful w,left_bounded w,complete_ball hw,
    center w hw,small_from_range (projection_trace w hw)⟩

theorem fixed_source [Fintype J] (w : Ultrafilter ℕ)
    (hw : (w : Filter ℕ) ≤ atTop) (L : J → Expr V) :
    FiniteFactor (tau w) ∧
    (Nonempty (HSModel .complex L) ↔
      ∃ X : V → Product w, (∀ v, X v ∈ unitary (Product w)) ∧
        ∀ i, polynomial X (L i) = 0) := by
  exact ⟨fixed_factor w hw,equations_iff L w hw⟩

end BoundaryDomains.Tracial
