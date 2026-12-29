import Statement.Bounds.TwoIdeals.UniformRows
import Paper.Bounds.Profiles.PaddedProfile
import Paper.Foundations.Packing.GameTrace

/-! # Vanishing finite edge sums are equivalent to vanishing of each term -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

open Loss Plateau
variable {V : Type} [Fintype V] {E : V → V → Prop}
  {Y : ∀ i : D.index, Table V (D.ord i)} {s : ℝ}

theorem edge_limits {X : Type} {ω : Filter X} (E : V → V → Prop)
    (f : X → V × V → ℝ) (hn : ∀ i e, 0 ≤ f i e) :
    Tendsto (fun i => ∑ e ∈ edges E, f i e) ω (𝓝 0) ↔
      ∀ u v, E u v → Tendsto (fun i => f i (u,v)) ω (𝓝 0) := by
  constructor
  · intro h u v he
    have hm : (u,v) ∈ edges E := by simp [edges,he]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => hn i _) (fun i => single_le_sum (fun e _ => hn i e) hm)
  · intro h
    have ht (e) (he : e ∈ edges E) : Tendsto (fun i => f i e) ω (𝓝 0) :=
      h e.1 e.2 (mem_filter.mp he).2
    simpa using tendsto_finsetSum (edges E) ht

theorem trace_sum {d : ℕ} (E : V → V → Prop) {P : Table V d}
    (hP : ∀ v, IsProjection (P v)) :
    traceError E P = ∑ e ∈ edges E, hsSquare (P e.1 * P e.2) := by
  rw [traceError,edges,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [hsSquare,BoundaryDomains.trace_cross (hP _) (hP _),Finset.sum_div,ite_div,zero_div]

end BoundaryDomains.Bounds.TwoIdeals
