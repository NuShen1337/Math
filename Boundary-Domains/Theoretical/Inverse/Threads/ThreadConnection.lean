import Statement.Inverse.Cubic.ThreadGraph
import Theoretical.Inverse.Port.TubeIndex

/-! # Lifting paths in the original graph -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem inside_thread (G : SimpleGraph V) (slot : V → Fin (n+1)) (x : V) (i j : Site n) :
    (thread G slot).Reachable (x,i) (x,j) := by
  let f : chain n →g thread G slot := ⟨Prod.mk x,fun e => Or.inl ⟨rfl,e⟩⟩
  exact ((chain_connected n) i j).map f

theorem along_thread (slot : V → Fin (n+1)) (p : G.Walk x y) (i j : Site n) :
    (thread G slot).Reachable (x,i) (y,j) := by
  induction p generalizing i with
  | nil => exact inside_thread _ _ _ _ _
  | @cons x u y e p ih =>
    have h : (thread G slot).Adj (x,evenSite (slot u)) (u,evenSite (slot x)) :=
      Or.inr ⟨e,rfl,rfl⟩
    exact (inside_thread _ _ _ _ _).trans (h.reachable.trans (ih _))

theorem thread_connected (slot : V → Fin (n+1)) (h : G.Connected) :
    (thread G slot).Connected := by
  have := h.nonempty
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := h x.1 y.1
  exact along_thread slot p x.2 y.2

end BoundaryDomains.Cubic
