import Statement.Bounds.HardComponents.BoundedLabels

/-! # Labels dominate components but need not be minimal -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem component_mem [Fintype V] {H : SimpleGraph V} {u v : V} :
    v ∈ component H u ↔ H.Reachable u v := by
  simp [component]

theorem component_eq [Fintype V] {H : SimpleGraph V} {u v : V} :
    component H u = component H v ↔ H.Reachable u v := by
  constructor
  · intro h
    rw [← component_mem,h]
    exact component_mem.mpr .rfl
  · intro h
    ext x
    rw [component_mem,component_mem]
    exact ⟨h.symm.trans,h.trans⟩

theorem Test.same_group (A : Test V s Δ) {u v : V}
    (h : A.hardGraph.Reachable u v) : A.group u = A.group v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (A.hard _ _ he.1 he.2)

theorem Test.component_subset [Fintype V] (A : Test V s Δ) (u : V) :
    component A.hardGraph u ⊆ A.group u := by
  intro v hv
  rw [A.same_group (component_mem.mp hv)]
  exact A.member v

theorem Test.graph_bound [Fintype V] (A : Test V s Δ) :
    A.hardGraph ≤ A.graph ∧
    (∀ u, (univ.filter (A.graph.Adj u)).card ≤ Δ) ∧
    ∀ u, (component A.hardGraph u).card ≤ s := by
  refine ⟨fun _ _ h => h.1,?_,fun u => (card_le_card (A.component_subset u)).trans (A.size u)⟩
  intro u
  have e : univ.filter (A.graph.Adj u) = A.adj u := by
    ext v
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [e]
  exact A.degree u

end BoundaryDomains.Bounds.Worst
