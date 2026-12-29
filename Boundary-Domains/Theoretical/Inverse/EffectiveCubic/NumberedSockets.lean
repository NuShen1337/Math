import Statement.Inverse.EffectiveCubic.PlugNumbering
import Theoretical.Inverse.Joining.JoinedTransfer
import Theoretical.Inverse.EffectiveCubic.CodeTransfer

/-! # Each numbered spare incidence contributes exactly one copy of the ring cost -/

namespace BoundaryDomains.CodeGraph

open Cubic SimpleGraph
open scoped Classical

variable {n : ℕ} {V : Type} {G : SimpleGraph V} {x : V}

theorem degree_bound {a b : Fintype (G.neighborSet x)}
    (h : @SimpleGraph.degree V G x a ≤ 3) : @SimpleGraph.degree V G x b ≤ 3 := by
  rw [Subsingleton.elim b a]
  exact h

theorem socket_count (D : Diagram) : Fintype.card (Socket D.G) = Fintype.card (Spare D) := by
  exact (Fintype.card_congr (socketIndex D)).trans (Fintype.card_fin _)

theorem seal_window (D : Diagram) (M : Pairs n) (hn : 0 < n) (hj : 0 < Cycle.jump n) :
    WindowTransfer D.G (D.seal M).G (D.plugCost n) 1 (Cycle.jump n/2) := by
  let e : (D.seal M).G ≃g joinPorts D.G (withPairs M) (port n) :=
    graphIso (plugged D M) (plugNumber D n)
  have h := ports_transfer D.G M hn hj
  rw [socket_count] at h
  exact iso_window e h

end BoundaryDomains.CodeGraph
