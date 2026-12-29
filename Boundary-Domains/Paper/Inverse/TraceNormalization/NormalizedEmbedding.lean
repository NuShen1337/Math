import Paper.Inverse.TraceNormalization.MetricRepresentatives
import Theoretical.Inverse.ScalarOrientation.OrientedCorner

/-! # A lift of the oriented rank map is a trace-preserving matrix embedding -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows} {w : ℂ}
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {φ : R →+* D.Space}

theorem embedding_from_rows (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I)
    (U : R → D.Rows) (he : ∀ x, D.reduce (U x) = φ x) (hc : ∀ x, D.controlled (U x)) :
    ∃ M : MatrixEmbedding τ, M.index = D.index ∧ HEq M.w D.ω ∧
      HEq M.dim D.ord ∧ HEq M.value U := by
  refine ⟨⟨D.index,D.ω,D.ord,Eventually.of_forall D.pos,U,hc,?_,?_,?_,?_,?_,?_⟩,
    rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  · exact fun z => metric_scalar F hφ hi (he _) (hc _)
  · intro x y
    apply controlled_negligible ((hc (x+y)).sub ((hc x).add (hc y)))
    rw [← reduce_eq,he,map_add,map_add,he,he]
  · intro x y
    apply controlled_negligible ((hc (x*y)).sub ((hc x).mul (hc y)))
    rw [← reduce_eq,he,map_mul,map_mul,he,he]
  · intro x
    apply controlled_negligible ((hc (star x)).sub (hc x).adj)
    rw [← reduce_eq,he,← reduce_star,he,hφ]
  · exact fun x => injective_metric F hφ hi (he x) (hc x)
  · exact fun x => oriented_trace F hφ hi x (he x) (hc x)

theorem normalize_embedding (F : FiniteFactor τ) (hφ : PreservesStar φ) :
    ∃ (C : FrameChoice D) (bar : Bool) (ψ : R →+* C.target.Space), PreservesStar ψ ∧
      (∀ x A, D.reduce A = φ x → ψ x = C.target.reduce (C.oriented bar A)) ∧
      (∀ z, IsAlgebraic ℚ z → ψ (algebraMap ℂ R z) = algebraMap ℂ C.target.Space z) ∧
      ∃ (U : R → C.target.Rows) (M : MatrixEmbedding τ),
        (∀ x, C.target.reduce (U x) = ψ x ∧ C.target.controlled (U x)) ∧
        M.index = D.index ∧ HEq M.w D.ω ∧ HEq M.dim C.size ∧ HEq M.value U := by
  obtain ⟨C,b,ψ,hψ,hr,hs⟩ := normalized_corner hφ F.scalarStar
  choose U he hc using bounded_representative F hψ
  have hi : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  obtain ⟨M,hM⟩ := embedding_from_rows F hψ (hs _ hi) U he hc
  exact ⟨C,b,ψ,hψ,hr,hs,U,M,fun x => ⟨he x,hc x⟩,hM⟩

end BoundaryDomains.RankRing
