import Theoretical.Inverse.MixedApproximation.WordImages
import Theoretical.Inverse.RankIdeal.LiftMatrix

/-! # Normalized rectangular ranks tend to the quotient rank with arbitrary finite index sets -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

variable {D : Tower} {φ : R →+* D.Space} {X : I → R} {U : I → D.Rows}
variable [Fintype J] [Fintype K]

theorem rectangular_rank_limit (hφ : PreservesStar φ)
    (hs : ∀ z, IsAlgebraic ℚ z → φ (algebraMap ℂ R z) = algebraMap ℂ D.Space z)
    (hu : ∀ v, D.reduce (U v) = φ (X v)) (p : Matrix J K (WordSum I))
    (hp : ∀ j k, AlgebraicWords (p j k)) :
    Tendsto (fun i => ((flat (rectangularValue (fun v => U v i) p)).rank : ℝ) / D.ord i)
      (D.ω : Filter D.index) (𝓝 (D.rk ((rectangularValue X p).map φ))) := by
  let M : Matrix J K D.Rows :=
    Matrix.of fun j k i => sumValue (fun v => U v i) (p j k)
  have he : M.map D.reduce = (rectangularValue X p).map φ :=
    Matrix.ext fun j k => algebraic_word_lift hφ hs hu (hp j k)
  rw [← he]
  exact rk_limit M

theorem unequal_scalars_full_rank {d : ℕ} (hd : 0 < d) {a b : ℂ} (h : a ≠ b) :
    (((((a-b) • (1 : Square d)).rank):ℝ)/d) = 1 := by
  have hv : IsUnit ((a-b) • (1 : Square d)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map _
  rw [rank_of_isUnit _ hv,Fintype.card_fin,div_self (by positivity : (d:ℝ) ≠ 0)]

end BoundaryDomains.RankRing
