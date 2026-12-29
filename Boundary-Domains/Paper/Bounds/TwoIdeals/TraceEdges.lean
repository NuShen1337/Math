import Theoretical.Inverse.Programs.TraceThreshold
import Paper.Bounds.TwoIdeals.EdgeNull
import Theoretical.Foundations.Costs.Penalty

/-! # Edge products in the trace ideal and the limiting score -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

open Loss Plateau
variable {V : Type} [Fintype V] {E : V → V → Prop}
  {Y : ∀ i : D.index, Table V (D.ord i)} {s : ℝ}

theorem trace_criterion (E : V → V → Prop) (hY : ∀ i v, IsProjection (Y i v)) :
    Tendsto (fun i => traceError E (Y i)) (D.ω : Filter D.index) (𝓝 0) ↔
      ∀ u v, E u v → Tendsto (fun i => hsSquare (Y i u * Y i v))
        (D.ω : Filter D.index) (𝓝 0) := by
  simp_rw [trace_sum E (hY _)]
  exact edge_limits E (fun i e => hsSquare (Y i e.1 * Y i e.2)) (fun _ _ => hs_nonneg _)

theorem upper_score (hY : ∀ i v, IsProjection (Y i v))
    (he : Tendsto (fun i => traceError E (Y i)) (D.ω : Filter D.index) (𝓝 0))
    (hs : Tendsto (fun i => score (Y i)) (D.ω : Filter D.index) (𝓝 s)) :
    s ≤ soft .complex E := by
  refine le_soft fun z hz => ?_
  have hu := hs.sub (he.div_const (z^2))
  rw [zero_div,sub_zero] at hu
  refine le_of_tendsto hu (Eventually.of_forall fun i => ?_)
  obtain ⟨_,hf,h⟩ := trace_to_window E (Y i) (hY i) hz
  exact h.trans (hf.le_envelope (D.pos i))

theorem trace_realization (E : V → V → Prop) {x : ℝ × ℝ}
    (hh : Tendsto D.ord (D.ω : Filter D.index) atTop) :
    x ∈ region E ↔ ∃ Y : ∀ i : D.index, Table V (D.ord i),
      (∀ i v, IsProjection (Y i v)) ∧
      Tendsto (fun i => score (Y i)) (D.ω : Filter D.index) (𝓝 x.1) ∧
      Tendsto (fun i => price E (Y i)) (D.ω : Filter D.index) (𝓝 x.2) ∧
      ∀ u v, E u v → Tendsto (fun i => hsSquare (Y i u * Y i v))
        (D.ω : Filter D.index) (𝓝 0) := by
  rw [prescribed_orders hh]
  constructor
  · rintro ⟨Y,hy,ht⟩
    exact ⟨Y,hy,ht.fst_nhds.fst_nhds,ht.fst_nhds.snd_nhds,
      (trace_criterion E hy).mp ht.snd_nhds⟩
  · rintro ⟨Y,hy,hs,hp,hh⟩
    exact ⟨Y,hy,(hs.prodMk_nhds hp).prodMk_nhds ((trace_criterion E hy).mpr hh)⟩

end BoundaryDomains.Bounds.TwoIdeals
