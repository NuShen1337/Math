import Statement.Foundations.RetainedCode.ListedGraphs
import Theoretical.Foundations.GameCoding.FiniteRead
import Theoretical.Foundations.FullWindow.AllowedGraph

/-! # Detecting an empty question and handling the two-list convention -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem Games.survive_iff (H : Games) (e) :
    H.survive e ↔ ∀ x, ((H.arena e).allowed x).Nonempty := by
  constructor
  · intro h x
    obtain ⟨a,ha,hh⟩ := h x.val x.isLt
    exact ⟨⟨a,ha⟩,((H.arena e).allowed_iff x _).mpr
      (fun he => hh ((H.rejection e x x _ _).mpr he))⟩
  · intro h x hx
    obtain ⟨a,ha⟩ := h ⟨x,hx⟩
    exact ⟨a.val,a.isLt,fun he => ((H.arena e).allowed_iff _ _).mp ha
      ((H.rejection e _ _ a a).mp he)⟩

theorem separate.all_vertices (hs : separate G) : G.vertices = univ := by
  ext u
  rw [Arena.vertex_iff,Arena.allowed_iff,Arena.rejects,hs.zero]
  simp

theorem separate.survives (hs : separate (H.arena e)) : H.survive e := by
  rw [Games.survive_iff]
  intro x
  refine ⟨⟨0,(H.arena e).answers⟩,?_⟩
  rw [Arena.allowed_iff,Arena.rejects,hs.zero]
  simp

end BoundaryDomains.Effective
