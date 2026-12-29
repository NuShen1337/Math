import Paper.Bounds.TwoIdeals.RankEdges
import Paper.Bounds.TwoIdeals.TraceEdges
import Paper.Bounds.Profiles.TwoLosses

/-! # Both sharp endpoints on the same prescribed orders -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

open Loss Plateau
variable {V : Type} [Fintype V] {E : V → V → Prop}
  {Y : ∀ i : D.index, Table V (D.ord i)} {s : ℝ}

theorem ideal_endpoints (E : V → V → Prop)
    (hh : Tendsto D.ord (D.ω : Filter D.index) atTop) :
    (∃ P : ∀ i : D.index, Table V (D.ord i), (∀ i v, IsProjection (P i v)) ∧
      (∀ u v, E u v → D.null (fun i => P i u * P i v)) ∧
      Tendsto (fun i => score (P i)) (D.ω : Filter D.index) (𝓝 (strict .complex E))) ∧
    (∃ P : ∀ i : D.index, Table V (D.ord i), (∀ i v, IsProjection (P i v)) ∧
      (∀ u v, E u v → Tendsto (fun i => hsSquare (P i u * P i v))
        (D.ω : Filter D.index) (𝓝 0)) ∧
      Tendsto (fun i => score (P i)) (D.ω : Filter D.index) (𝓝 (soft .complex E))) := by
  · constructor
    · obtain ⟨P,hp,hs,ht,_⟩ := (trace_realization E hh).mp (strict_member E)
      exact ⟨P,hp,(rank_criterion E P).mp ht,hs⟩
    · obtain ⟨b,hb⟩ := soft_member E
      obtain ⟨P,hp,hs,_,ht⟩ := (trace_realization E hh).mp hb
      exact ⟨P,hp,ht,hs⟩

end BoundaryDomains.Bounds.TwoIdeals
