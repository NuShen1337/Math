import Paper.Inverse.TraceNormalization.TraceLimitsRank
import Paper.Inverse.Comparison.SupportComparison
import Theoretical.Inverse.ScalarOrientation.LiftSign

/-! # Identification of the limiting trace on every source projection -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows} {w : ℂ}
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {φ : R →+* D.Space}

theorem scalar_rank_limit (A : D.Rows) :
    Tendsto (fun i => ((A i).rank:ℝ) / D.ord i) (D.ω : Filter D.index)
      (𝓝 (D.rk (Matrix.of fun _ _ : Unit => D.reduce A))) := by
  let M : Matrix Unit Unit D.Rows := Matrix.of fun _ _ => A
  apply (rk_limit M).congr
  intro i
  have he : (flat (panel M i)).rank = (A i).rank := by
    refine le_antisymm ?_ ?_
    · exact (entry_rank (panel M i)).trans (by simp [entryCost,panel,M])
    · exact rank_submatrix_le (flat (panel M i)) (fun j => ((),j)) (fun j => ((),j))
  rw [count,he]

theorem projection_rank (F : FiniteFactor τ) (hφ : PreservesStar φ) {p : R}
    (hp : IsStarProjection p) : D.rk (Matrix.of fun _ _ : Unit => φ p) = (τ p).re := by
  let P : Matrix Unit Unit R := Matrix.of fun _ _ => p
  have h₁ : Pᴴ = P := Matrix.ext fun _ _ => hp.isSelfAdjoint.star_eq
  have h₂ : P*P = P := by
    ext i j
    simp [P,Matrix.mul_apply,hp.isIdempotentElem.eq]
  have he : Supports P P := ⟨⟨h₁,h₂⟩,h₂,fun _ h => h⟩
  exact (support_comparison F hφ he).trans (by simp [mtrace,P])

theorem projection_means (F : FiniteFactor τ) (hφ : PreservesStar φ) {p : R}
    (hp : IsStarProjection p) (ha : D.controlled A) (he : D.reduce A = φ p) :
    Tendsto (fun i => mean (A i)) (D.ω : Filter D.index) (𝓝 ((τ p).re:ℂ)) := by
  have hs : star (φ p) = φ p := by rw [← hφ,hp.isSelfAdjoint.star_eq]
  have hi : φ p * φ p = φ p := by rw [← map_mul,hp.isIdempotentElem.eq]
  obtain ⟨P,hP,hp'⟩ := projection_rows hs hi
  have hC : D.controlled P := ⟨1,fun i => (hp' i).norm_le_one⟩
  apply controlled_mean_congr hC ha (hP.trans he.symm)
  have h := scalar_rank_limit P
  rw [hP,projection_rank F hφ hp] at h
  exact ((Complex.continuous_ofReal.tendsto _).comp h).congr
    (fun i => (mean_projection (hp' i)).symm)

end BoundaryDomains.RankRing
