import Theoretical.Bounds.EdgeColors.ConflictBound
import Theoretical.Bounds.Distances.Color

/-! # Coloring with the closed neighborhood bound, including zero colors -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem palette {W : Type} [Fintype W] (S : W → Finset W) (hs : ∀ w, w ∈ S w)
    (hq : ∀ w, (S w).card ≤ q) :
    ∃ c : W → Fin q, ∀ u v, u ∈ S v → v ∈ S u → c u = c v → u = v := by
  cases q with
  | zero =>
    have empty (w : W) : False := (card_pos.mpr ⟨w,hs w⟩).not_ge (hq w)
    exact ⟨fun w => (empty w).elim,fun u => (empty u).elim⟩
  | succ k =>
    let T : Finset (W × W) := univ.filter fun a => a.1 ∈ S a.2 ∧ a.2 ∈ S a.1
    have hc : Covers S T := ⟨hs,fun _ he => (mem_filter.mp he).2⟩
    obtain ⟨c,hc'⟩ := group_colors (k := k) hc (fun w => by rw [add_comm]; exact hq w)
    refine ⟨c,fun u v hu hv h => ?_⟩
    by_contra hne
    exact hc' (u,v) (mem_filter.mpr ⟨mem_univ _,hu,hv⟩) hne h

variable [Fintype V]

theorem edge_colors (hr : ∀ u, (soft G u).card ≤ r) :
    ∃ c : ↥(edges G) → Fin (2*(Δ+1)*r), separates G c := by
  obtain ⟨c,hc⟩ := palette (peers G) (own_peer G) (peer_count hr)
  refine ⟨c,fun u v h e he f hf => hc e f ?_ (peer_of_near h he hf)⟩
  exact peer_of_near (h.imp Eq.symm (G.symmetric u v)) hf he

theorem vertex_colors (G : Test V s Δ) :
    ∃ c : V → Fin (Δ+1), ∀ u v, v ∈ G.adj u → c u ≠ c v := by
  obtain ⟨c,hc⟩ := palette (fun u => insert u (G.adj u)) (fun _ => mem_insert_self _ _)
    (fun u => (card_insert_le _ _).trans (Nat.add_le_add_right (G.degree u) 1))
  exact ⟨c,fun u v h he => adj_ne h (hc u v (mem_insert_of_mem (G.symmetric u v h))
    (mem_insert_of_mem h) he)⟩

end BoundaryDomains.Bounds.Bridge
