import Theoretical.Foundations.GameCoding.QuestionNumbering

/-! # Printing a labelled partition together with the graph -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

variable {H : Games} {e i j a b : ℕ}

theorem Games.numbering (H : Games) : Numbering H.samples H.clique := by
  intro e
  refine ⟨?_,H.clique_onto e,?_⟩
  · intro i hi
    obtain ⟨u,hu⟩ := (number (H.questions e) (H.answers e)).surjective ⟨i,hi⟩
    have he : (number _ _ u).val = i := congrArg Fin.val hu
    rw [← he,H.clique_at]
    exact (cliqueNumber u).isLt
  · intro i hi j hj hn he
    exact H.clique_edge e ⟨i,hi⟩ ⟨j,hj⟩ hn he

theorem PrintedGames.cliques (h : PrintedGames H) : Run Zero H.clique := by
  have hn : Run Zero (fun z : ℕ × ℕ => H.answers z.1) := h.answers.comp Run.fst
  exact (Run.snd.neqNat (Run.const 0)).ite (Run.const 0)
    (((Run.snd.nsub (Run.const 1)).ndiv hn).nadd (Run.const 1))

end BoundaryDomains.Effective
