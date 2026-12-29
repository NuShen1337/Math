import Paper.Inverse.TraceNormalization.SourceMeans
import Paper.Inverse.TraceNormalization.EqualOnProjections
import Theoretical.Inverse.TraceNormalization.TraceAgreement

/-! # Trace preservation on every bounded representative in the chosen orientation -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows} {w : ℂ}
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {φ : R →+* D.Space}

theorem oriented_trace (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I) (x : R)
    (he : D.reduce A = φ x) (ha : D.controlled A) :
    Tendsto (fun i => mean (A i)) (D.ω : Filter D.index) (𝓝 (τ x)) := by
  obtain ⟨σ,hσ⟩ := source_mean_functional F hφ
  have hs := source_mean_properties F hφ hi hσ
  have hp (p : R) (h : IsStarProjection p) : (σ p).re = (τ p).re := by
    obtain ⟨U,hU,hc⟩ := bounded_representative F hφ p
    rw [tendsto_nhds_unique (hσ p U hU hc) (projection_means F hφ h hc hU),
      Complex.ofReal_re]
  let inst := F.leftAlgebra
  let ord := F.actionOrder
  let so := F.actionStarOrdered
  have ht := additive_trace_agrees (σ := σ) F F.norm_leftAlgebra (fun a => (hs a).1) hp
    (fun a => (hs a).2.1) (fun a => (hs a).2.2) x
  rw [← ht]
  exact hσ x A he ha

end BoundaryDomains.RankRing
