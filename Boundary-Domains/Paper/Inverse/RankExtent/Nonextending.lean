import Theoretical.Inverse.RankExtent.ScalarImage
import Paper.Inverse.Transfer.RankFailure
import Paper.Inverse.FiniteTrace.SourceFactor

/-! # A map from the scalar factor which cannot extend to the tracial product -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] {D : Tower}

open Tracial

theorem scalar_nonextension {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop) (D : Tower) :
    Function.Injective (algebraMap ℂ (Product w)) ∧
    PreservesStar (algebraMap ℂ (Product w)) ∧ PreservesStar (scalars D) ∧
    ¬ ∃ φ : Product w →+* D.Space, PreservesStar φ ∧
      φ.comp (algebraMap ℂ (Product w)) = scalars D := by
  have F := fixed_factor w hw
  refine ⟨?_,fun z => (F.scalarStar z).symm,scalars_preserve_star D,?_⟩
  · intro x y he
    exact (F.normalized x).symm.trans ((congrArg (tau w) he).trans (F.normalized y))
  rintro ⟨φ,hφ,_⟩
  exact source_fails hw ⟨D,φ,hφ⟩

end BoundaryDomains.RankRing
