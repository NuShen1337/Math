import Theoretical.Inverse.EffectiveCubic.CodeTransfer
import Theoretical.Inverse.EffectiveCubic.PathPortIso
import Theoretical.Inverse.Joining.HubTransfer
import Theoretical.Inverse.Threads.ThreadConnection
import Theoretical.Inverse.Threads.ThreadTransfer
import Theoretical.Inverse.Joining.ComposeWindow

/-! # Expansion to a connected graph of degree at most three -/

namespace BoundaryDomains.CodeGraph

open Cubic SimpleGraph
open scoped Classical

variable {r : ℕ}

theorem paths_spec (D : Diagram) (hr : 0 < r) :
    (D.paths r).G.Connected ∧ (∀ x, (D.paths r).G.degree x ≤ 3) ∧
      (r:ℕ∞) ≤ (D.paths r).G.egirth ∧
      ∃ B ρ : ℝ, WindowTransfer D.G (D.paths r).G (D.pathCost r) B ρ := by
  let slot := pathSlot (hubNumber D) r
  let e : (D.paths r).G ≃g thread (fan D.G) slot :=
    graphIso (hubGraph D r) (pathNumber D r)
  obtain ⟨hd,hg⟩ := path_bounds (hubNumber D) (fan D.G) hr
  have h := compose_window (fan_transfer D.G) (thread_transfer (fan D.G) slot)
  exact ⟨e.connected_iff.mpr (thread_connected slot (fan_connected D.G)),
    fun x => (e.degree_eq x).symm.le.trans (hd _),e.egirth_eq.symm ▸ hg,
    _,_,iso_window e h⟩

end BoundaryDomains.CodeGraph
