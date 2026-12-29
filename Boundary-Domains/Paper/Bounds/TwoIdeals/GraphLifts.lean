import Paper.Bounds.TwoIdeals.MeasuredLift

/-! # Every bounded family of graph projections modulo the trace ideal obeys the soft bound -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

open Loss Plateau
variable {V : Type} [Fintype V] {E : V → V → Prop}
  {Y : ∀ i : D.index, Table V (D.ord i)} {s : ℝ}

theorem graph_lifts (A : V → Family D) (ha : ∀ v, TraceNull (star (A v)-A v))
    (hi : ∀ v, TraceNull (A v*A v-A v))
    (he : ∀ u v, E u v → TraceNull (A u*A v))
    (hs : Tendsto (fun i => ∑ v, (Tracial.mean ((A v).val i)).re)
      (D.ω : Filter D.index) (𝓝 s)) :
    s ≤ soft .complex E ∧
      ∃ P : V → Family D, (∀ i v, IsProjection ((P v).val i)) ∧
        (∀ v, TraceNull (A v-P v)) ∧
        Tendsto (fun i => traceError E (fun v => (P v).val i))
          (D.ω : Filter D.index) (𝓝 0) ∧
        Tendsto (fun i => score (fun v => (P v).val i))
          (D.ω : Filter D.index) (𝓝 s) := by
  obtain ⟨P,hp,hc,_⟩ := lift_words A ha hi
  have ht := measured_lift A P hp hc hs
  have hu := lifted_edges A P hp hc he
  exact ⟨upper_score hp hu ht,P,hp,hc,hu,ht⟩

end BoundaryDomains.Bounds.TwoIdeals
