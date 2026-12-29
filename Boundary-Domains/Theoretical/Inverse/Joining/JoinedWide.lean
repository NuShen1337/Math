import Statement.Inverse.Cubic.JoinedCubic
import Theoretical.Inverse.Girth.SumGirth

/-! # Every walk out of a copy uses its only bridge -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V] {J : SimpleGraph W} {w : W}

theorem port_exit (s : Socket G)
    (p : (joinPorts G J w).Walk (.inr (s,w)) (.inl s.1)) :
    s(Sum.inr (s,w),Sum.inl s.1) ∈ p.edges := by
  by_contra hn
  let P : Completion G W → Prop := Sum.elim (fun _ => False) (fun v => v.1 = s)
  suffices P (.inl s.1) from this
  refine walk_cut p (P:=P) rfl ?_
  rintro (u|⟨t,i⟩) (v|⟨b,j⟩) e h hp
  · exact hp
  · exact False.elim hp
  · change t = s at hp
    change t.1 = v ∧ i = w at e
    obtain ⟨rfl,rfl⟩ := e
    subst t
    exact (hn h).elim
  · exact e.1.symm.trans hp

theorem join_wide (w : W) (hg : (r:ℕ∞) ≤ G.egirth)
    (hj : (r:ℕ∞) ≤ J.egirth) : (r:ℕ∞) ≤ (joinPorts G J w).egirth := by
  apply girth_by_returns (sum_wide hg (layers_wide (Socket G) hj))
  rintro (x|⟨s,i⟩) (y|⟨t,j⟩) e hn p hp
  · exact (hn e).elim
  · change t.1 = x ∧ j = w at e
    obtain ⟨rfl,rfl⟩ := e
    have h := port_exit t p.reverse
    rw [edges_reverse,List.mem_reverse,Sym2.eq_swap] at h
    exact (hp h).elim
  · change s.1 = y ∧ i = w at e
    obtain ⟨rfl,rfl⟩ := e
    exact (hp (port_exit s p)).elim
  exact (hn e).elim

end BoundaryDomains.Cubic
