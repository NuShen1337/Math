import Theoretical.Foundations.GameCoding.OrderedVertices
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences

/-! # The edge algorithm on the entire numbered graph -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem Games.edge_at (H : Games) (e) (i j : Fin (H.questions e*H.answers e+1)) :
    H.edge e i j ↔ (H.samples.table e).G.Adj i j := by
  obtain ⟨u,rfl⟩ := (number (H.questions e) (H.answers e)).surjective i
  obtain ⟨v,rfl⟩ := (number (H.questions e) (H.answers e)).surjective j
  change _ ↔ (label (H.arena e).graph (number _ _)).G.Adj _ _
  rw [label_adj,Games.edge,H.test_at,H.test_at]
  exact and_congr (not_congr (Fin.val_inj.trans (number _ _).injective.eq_iff)) Iff.rfl

end BoundaryDomains.Effective
