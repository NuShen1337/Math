import Paper.Bounds.TwoIdeals.TraceProductsAtOrder
import Paper.Bounds.TwoIdeals.TraceEdges

/-! # The limiting trace score is independent of a bounded choice of lifts -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

open Loss Plateau
variable {V : Type} [Fintype V] {E : V → V → Prop}
  {Y : ∀ i : D.index, Table V (D.ord i)} {s : ℝ}

theorem measured_lift (A P : V → Family D)
    (hp : ∀ i v, IsProjection ((P v).val i)) (he : ∀ v, TraceNull (A v-P v))
    (hs : Tendsto (fun i => ∑ v, (Tracial.mean ((A v).val i)).re)
      (D.ω : Filter D.index) (𝓝 s)) :
    Tendsto (fun i => score (fun v => (P v).val i)) (D.ω : Filter D.index) (𝓝 s) := by
  have h (v : V) : Tendsto (fun i => (Tracial.mean ((A v).val i)).re -
      (Tracial.mean ((P v).val i)).re) (D.ω : Filter D.index) (𝓝 0) := by
    have hu := (Complex.continuous_re.tendsto _).comp (he v).means
    exact hu.congr (fun i => congrArg Complex.re (Tracial.mean_sub _ _))
  have ht := hs.sub (tendsto_finsetSum univ (fun v _ => h v))
  simp only [Finset.sum_const_zero,sub_zero] at ht
  refine ht.congr (fun i => ?_)
  rw [Finset.sum_sub_distrib,sub_sub_cancel]
  simp only [score,totalRank,Nat.cast_sum,Finset.sum_div,Tracial.mean_projection (hp i _),
    Complex.ofReal_re]

theorem lifted_edges (A P : V → Family D)
    (hp : ∀ i v, IsProjection ((P v).val i)) (he : ∀ v, TraceNull (A v-P v))
    (ha : ∀ u v, E u v → TraceNull (A u*A v)) :
    Tendsto (fun i => traceError E (fun v => (P v).val i))
      (D.ω : Filter D.index) (𝓝 0) := by
  apply (trace_criterion E hp).mpr
  intro u v huv
  have h := (reverse_error (product_error (he u) (he v))).add (ha u v huv)
  rw [sub_add_cancel] at h
  exact h

end BoundaryDomains.Bounds.TwoIdeals
