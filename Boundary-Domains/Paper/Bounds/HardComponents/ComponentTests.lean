import Theoretical.Bounds.HardComponents.ReachableLabels

/-! # Test labels characterize graphs with bounded hard components -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem component_test [Fintype V] (G H : SimpleGraph V) (hsub : H ≤ G)
    (hg : ∀ u, (univ.filter (G.Adj u)).card ≤ Δ)
    (hs : ∀ u, (component H u).card ≤ s) :
    ∃ A : Test V s Δ, A.graph = G ∧ A.hardGraph = H ∧
      A.group = component H ∧ ∀ u v, A.group u = A.group v ↔ H.Reachable u v := by
  let A : Test V s Δ := {
    adj u := univ.filter (G.Adj u)
    group := component H
    fixed u v := decide (H.Adj u v)
    loopless u h := G.loopless.irrefl u (mem_filter.mp h).2
    symmetric u v h := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩
    fixed_symm u v := by simp only [SimpleGraph.adj_comm (G := H) (u := u) (v := v)]
    degree := hg
    member _ := component_mem.mpr .rfl
    size := hs
    hard _ _ _ h := component_eq.mpr (of_decide_eq_true h).reachable }
  refine ⟨A,?_,?_,rfl,fun _ _ => component_eq⟩
  · ext u v
    change v ∈ univ.filter (G.Adj u) ↔ G.Adj u v
    simp
  · ext u v
    change v ∈ univ.filter (G.Adj u) ∧ decide (H.Adj u v) = true ↔ H.Adj u v
    simp only [mem_filter,mem_univ,true_and,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩

theorem labels_iff [Fintype V] (G H : SimpleGraph V) :
    (∃ A : Test V s Δ, A.graph = G ∧ A.hardGraph = H) ↔
      H ≤ G ∧ (∀ u, (univ.filter (G.Adj u)).card ≤ Δ) ∧
      ∀ u, (component H u).card ≤ s := by
  constructor
  · rintro ⟨A,rfl,rfl⟩
    exact A.graph_bound
  · rintro ⟨hsub,hg,hs⟩
    obtain ⟨A,h₁,h₂,_⟩ := component_test G H hsub hg hs
    exact ⟨A,h₁,h₂⟩

end BoundaryDomains.Bounds.Worst
