import Statement.Foundations.GameCoding.GamePrinting

/-! # Decoding valid questions and answers -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem Games.weight_at (H : Games) (e) (x y : Fin (H.questions e)) :
    H.weight e x y = (H.arena e).weight x y := by
  simp only [Games.weight,x.isLt,y.isLt,↓reduceDIte]

theorem Games.bad_at (H : Games) (e) (x y : Fin (H.questions e)) (a b : Fin (H.answers e)) :
    H.bad e x y a b ↔ (H.arena e).bad x y a b = true := by
  exact ⟨fun ⟨_,_,_,_,h⟩ => h,fun h => ⟨x.isLt,y.isLt,a.isLt,b.isLt,h⟩⟩

theorem Games.rejection (H : Games) (e) (x y : Fin (H.questions e)) (a b : Fin (H.answers e)) :
    H.rejects e x y a b ↔ (H.arena e).rejects x y a b := by
  rw [Games.rejects,H.weight_at,H.bad_at]
  rfl

theorem separate.zero (hs : separate G) (x : Fin m) : G.weight x x = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (G.nonneg x x)
  intro ht
  obtain ⟨left,hl⟩ := hs
  obtain ⟨ha,hb⟩ := hl x x ht
  exact Bool.noConfusion (ha.symm.trans hb)

end BoundaryDomains.Effective
