import Statement.Inverse.Cubic.JoinedCubic

/-! # The bridge at a socket connects its entire copy -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V] {J : SimpleGraph W}

theorem join_connected (p : W) (hg : G.Connected) (hj : J.Connected) :
    (joinPorts G J p).Connected := by
  obtain ⟨x⟩ := hg.nonempty
  let f : G →g joinPorts G J p := ⟨Sum.inl,fun e => e⟩
  have hl (y : V) : (joinPorts G J p).Reachable (.inl x) (.inl y) :=
    (hg x y).map f
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl x,?_⟩
  rintro (y|⟨s,i⟩)
  · exact hl y
  have hb : (joinPorts G J p).Adj (.inl s.1) (.inr (s,p)) := ⟨rfl,rfl⟩
  let g : J →g joinPorts G J p := ⟨fun a => .inr (s,a),fun e => ⟨rfl,e⟩⟩
  exact (hl s.1).trans (hb.reachable.trans ((hj p i).map g))

end BoundaryDomains.Cubic
