import Theoretical.Inverse.Rectangular.RectangularCuts
import Theoretical.Inverse.Rectangular.RectangularComparison
import Theoretical.Inverse.Comparison.FaithfulMap
import Statement.Inverse.Comparison.SupportTests

/-! # A star-ring map reads the support trace without a continuity assumption -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {D : Tower} {φ : R →+* D.Space}

theorem mapped_support [Fintype I] [Fintype J] (ht : Tracial.FiniteFactor τ)
    (hφ : PreservesStar φ) (X : Matrix I J R) :
    ∃ P : Matrix J J R, Supports X P ∧ D.rk (X.map φ) = mtrace τ P :=
  rank_from_cuts ht (factorComparison R τ ht) (normalSupportCuts R τ ht) hφ X

theorem support_comparison [Fintype I] [Fintype J]
    (ht : Tracial.FiniteFactor τ) (hφ : PreservesStar φ)
    {X : Matrix I J R} {P : Matrix J J R} (hp : Supports X P) :
    D.rk (X.map φ) = mtrace τ P := by
  obtain ⟨Q,hq,he⟩ := mapped_support ht hφ X
  rwa [hq.unique hp] at he

theorem star_injective
    (ht : Tracial.FiniteFactor τ) (hφ : PreservesStar φ) :
    Function.Injective φ := by
  intro x y hxy
  let X : Matrix Unit Unit R := Matrix.of fun _ _ => x-y
  have hv : X.map φ = 0 := by
    ext i j
    simp [X,map_sub,hxy]
  have hz := zero_image ht (factorComparison R τ ht) (normalSupportCuts R τ ht) hφ hv
  exact sub_eq_zero.mp (congrArg (fun M : Matrix Unit Unit R => M () ()) hz)

end BoundaryDomains.RankRing
