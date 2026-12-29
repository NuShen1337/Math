import Theoretical.Inverse.EffectiveCubic.NumberedSockets
import Theoretical.Inverse.EffectiveCubic.FullMatching
import Paper.Inverse.Cubic.CubicConversion

/-! # Completing each spare incidence preserves degree, girth and transfer estimates -/

namespace BoundaryDomains.CodeGraph

open Cubic SimpleGraph
open scoped Classical

variable {r : ℕ}

theorem seal_spec (D : Diagram) (hr : 3 ≤ r) (hc : D.G.Connected)
    (hd : ∀ x, D.G.degree x ≤ 3) (hg : (r:ℕ∞) ≤ D.G.egirth) :
    (D.seal (fullPairs r)).G.Connected ∧ (D.seal (fullPairs r)).G.IsRegularOfDegree 3 ∧
      r ≤ (D.seal (fullPairs r)).G.girth ∧
      ∃ B ρ : ℝ, WindowTransfer D.G (D.seal (fullPairs r)).G (D.plugCost (portSize r)) B ρ := by
  obtain ⟨hp,hw,hj⟩ := fullPairs_port hr
  let p := port (portSize r)
  let M := fullPairs r
  let e : (D.seal M).G ≃g joinPorts D.G (withPairs M) p :=
    graphIso (plugged D M) (plugNumber D _)
  have h₁ := join_connected p hc hp
  have h₂ := joined_degree (G:=D.G) (withPairs M) p (fun x => degree_bound (hd x)) hj
  have h₃ := cubic_girth h₁ h₂ (join_wide p hg hw)
  exact ⟨e.connected_iff.mpr h₁,fun x => (e.degree_eq x).symm.trans (h₂ _),
    e.girth_eq.symm ▸ h₃,_,_,seal_window D M (by unfold portSize; omega)
      (Cycle.jump_positive _)⟩

end BoundaryDomains.CodeGraph
