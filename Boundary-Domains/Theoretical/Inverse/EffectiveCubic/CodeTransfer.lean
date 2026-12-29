import Statement.Inverse.EffectiveCubic.GraphNumbering
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences

/-! # An explicit renumbering preserves both directions of window transfer -/

namespace BoundaryDomains.CodeGraph

open Cubic SimpleGraph

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  {K : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
  {F : Coeff} {d : ℕ} {z a c B ρ : ℝ}

theorem iso_reaches (e : G ≃g H) (h : Reaches F G.Adj z a d) :
    Reaches F H.Adj z a d := by
  obtain ⟨hd,P,hp,hs⟩ := h
  have ht : score P ∈ scores F G.Adj d z := ⟨P,hp,rfl⟩
  have hh := Effective.iso_scores (G:=G) (H:=H) e.toEquiv
    (fun _ _ => e.map_rel_iff.symm) F d z ht
  obtain ⟨Q,hq,he⟩ := hh
  exact ⟨hd,Q,hq,he.symm ▸ hs⟩

theorem iso_window (e : G ≃g H) (h : WindowTransfer K H c B ρ) :
    WindowTransfer K G c B ρ := by
  exact ⟨h.factor,h.radius,
    fun hz hw hs => iso_reaches e.symm (h.build hz hw hs),
    fun hz hw hs => h.read hz hw (iso_reaches e hs)⟩

end BoundaryDomains.CodeGraph
