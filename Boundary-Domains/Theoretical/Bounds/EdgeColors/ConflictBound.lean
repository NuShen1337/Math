import Theoretical.Bounds.EdgeColors.Orientation

/-! # Bounding the number of edges in each conflict neighborhood -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable [Fintype V] {e f : ↥(edges G)} {u v : V}

theorem peer_of_near (huv : u = v ∨ v ∈ G.adj u)
    (he : e ∈ incident G u) (hf : f ∈ incident G v) : f ∈ peers G e := by
  refine mem_biUnion.mpr ⟨v,?_,hf⟩
  have hv : v ∈ insert u (G.adj u) := mem_insert.mpr (huv.imp_left Eq.symm)
  rcases incident_iff.mp he with rfl|rfl
  · exact mem_union_left _ hv
  · exact mem_union_right _ hv

theorem own_peer (G : Test V s Δ) (e : ↥(edges G)) : e ∈ peers G e :=
  peer_of_near (.inl rfl) (incident_iff.mpr (.inl rfl)) (incident_iff.mpr (.inl rfl))

theorem peer_count (hr : ∀ u, (soft G u).card ≤ r) (e : ↥(edges G)) :
    (peers G e).card ≤ 2*(Δ+1)*r := by
  let N (u : V) := insert u (G.adj u)
  have hn (u : V) : (N u).card ≤ Δ+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (G.degree u) 1)
  apply ((N e.val.1 ∪ N e.val.2).card_biUnion_le_card_mul (incident G) r
    (fun u _ => (incident_card G u).trans_le (hr u))).trans
  apply Nat.mul_le_mul_right
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (hn _) (hn _))

end BoundaryDomains.Bounds.Bridge
