import Theoretical.Foundations.RetainedCode.KeptNames
import Statement.Foundations.RetainedCode.ListedGraphs

/-! # The printed graph has exactly the retained vertices and edges -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem Games.direct_edge (H : Games) (e) (u v : Fin (H.questions e) × Fin (H.answers e)) :
    H.edge e (number _ _ (some u)) (number _ _ (some v)) ↔
      (H.arena e).graph.Adj (some u) (some v) := by
  rw [Games.edge,H.test_at,H.test_at,Arena.graph]
  exact and_congr (not_congr (Fin.val_inj.trans (number _ _).injective.eq_iff)) Iff.rfl

theorem Games.kept_numbering (H : Games) (e) :
    ∃ v : (H.arena e).vertices ≃ Fin (H.before e (H.width e)),
      H.keptGraph e = label (H.arena e).trimmed v ∧
        ∀ u, H.keptLabel (e,v u) = u.val.1.val := by
  obtain ⟨v,hv⟩ := H.compact_indices e
  refine ⟨v,?_,?_⟩
  · apply congrArg (Graph.mk (H.before e (H.width e)))
    ext i j
    obtain ⟨u,rfl⟩ := v.surjective i
    obtain ⟨w,rfl⟩ := v.surjective j
    change H.edge e (H.restore e (v u)) (H.restore e (v w)) ↔
      (H.arena e).trimmed.Adj (v.symm (v u)) (v.symm (v w))
    rw [hv,hv,v.symm_apply_apply,v.symm_apply_apply,H.direct_edge]
    rfl
  · intro u
    change H.q e (H.restore e (v u)) = _
    rw [hv]
    exact H.question_index e _ _

end BoundaryDomains.Effective
