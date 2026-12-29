import Theoretical.Inverse.Threads.ExternalLink
import Theoretical.Inverse.Girth.VertexCopies
import Theoretical.Inverse.Port.TubeGirth
import Theoretical.Inverse.Girth.EscapeWalk

/-! # The first different inter-path link forces a long detour -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem thread_wide [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    (r:ℕ∞) ≤ (thread G (place r)).egirth := by
  apply girth_by_returns (layers_wide V (chain_wide (span V r) r))
  intro x y e he p hp
  obtain ⟨g,hx,hy⟩ := e.resolve_left he
  rcases first_cross (layers V (chain (span V r))) p with ⟨q,_⟩|⟨a,b,f,hf,hm,q,hq⟩
  · exact (g.ne (layers_walk q).1).elim
  obtain ⟨_,ha,hb⟩ := f.resolve_left hf
  obtain ⟨eq,l,hl,_⟩ := layers_walk q
  have ne : y.1 ≠ b.1 := by
    intro h
    have hxa : x = a := Prod.ext eq (hx.trans (by rw [ha,h]))
    have hyb : y = b := Prod.ext h (hy.trans (by rw [hb,eq]))
    rw [← hxa,← hyb] at hm
    exact hp hm
  suffices r ≤ l.length by omega
  generalize hk : l.length = k
  have hh : ∃ t : (chain (span V r)).Walk x.2 a.2, t.length = k := ⟨l,hk⟩
  rw [hx,ha] at hh
  obtain ⟨t,rfl⟩ := hh
  exact slot_separation ne t

end BoundaryDomains.Cubic
