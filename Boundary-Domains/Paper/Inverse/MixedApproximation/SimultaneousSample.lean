import Paper.Inverse.MixedApproximation.PolynomialMeans
import Paper.Inverse.MixedApproximation.RectangularSupports
import Paper.Inverse.TraceNormalization.NormalizedEmbedding

/-! # One coordinate realizes both mixed moments and rectangular support traces -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
variable {D : Tower} {φ : R →+* D.Space} {X : I → R} {U : I → D.Rows}

variable [Fintype J] [Fintype K] {m n : K → Type} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]

theorem mixed_coordinate (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hs : ∀ z, IsAlgebraic ℚ z → φ (algebraMap ℂ R z) = algebraMap ℂ D.Space z)
    (hu : ∀ v, D.reduce (U v) = φ (X v)) (hU : ∀ v i, U v i ∈ unitary (Square (D.ord i)))
    (L : J → WordSum I) (p : ∀ k, Matrix (m k) (n k) (WordSum I))
    (hp : ∀ k a b, AlgebraicWords (p k a b)) :
    ∃ P : ∀ k, Matrix (n k) (n k) R, (∀ k, Supports (rectangularValue X (p k)) (P k)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (D.ω : Filter D.index),
        (∀ j, ‖mean (sumValue (fun v => U v i) (L j)) - τ (sumValue X (L j))‖ < ε) ∧
        ∀ k, |((flat (rectangularValue (fun v => U v i) (p k))).rank : ℝ) / D.ord i -
          mtrace τ (P k)| < ε := by
  choose P hP hr using fun k => support_rank_limit F hφ hs hu (p k) (hp k)
  have hi : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  refine ⟨P,hP,fun ε hε => Eventually.and ?_ ?_⟩
  · apply eventually_all.mpr
    intro j
    have h := polynomial_mean_limit F hφ (hs _ hi) hu hU (L j)
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp h ε hε
  · apply eventually_all.mpr
    intro k
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hr k) ε hε

theorem finite_mixed_sample (F : FiniteFactor τ) (hr : MapsToRank R)
    (hx : ∀ v, X v ∈ unitary R) (L : J → WordSum I)
    (p : ∀ k, Matrix (m k) (n k) (WordSum I)) (hp : ∀ k a b, AlgebraicWords (p k a b)) :
    ∃ P : ∀ k, Matrix (n k) (n k) R, (∀ k, Supports (rectangularValue X (p k)) (P k)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (Y : I → Square d), 0 < d ∧ (∀ v, Y v ∈ unitary (Square d)) ∧
        (∀ j, ‖mean (sumValue Y (L j)) - τ (sumValue X (L j))‖ < ε) ∧
        ∀ k, |((flat (rectangularValue Y (p k))).rank : ℝ) / d - mtrace τ (P k)| < ε := by
  obtain ⟨E,ρ,hρ⟩ := hr
  obtain ⟨C,_,ψ,hψ,_,hs⟩ := normalized_corner hρ F.scalarStar
  choose V hV hv using fun v => unit_lift (unitary_map ψ hψ (hx v))
  obtain ⟨P,hP,h⟩ := mixed_coordinate F hψ hs hV hv L p hp
  refine ⟨P,hP,fun ε hε => ?_⟩
  obtain ⟨i,hi⟩ := (h ε hε).exists
  exact ⟨C.size i,fun v => V v i,C.target.pos i,fun v => hv v i,hi⟩

end BoundaryDomains.RankRing
