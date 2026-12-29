import Statement.Foundations.GameCoding.QuestionCode
import Theoretical.Foundations.GameCoding.ComputeGameGraph
import Theoretical.Foundations.Saturation.QuestionEdges

/-! # All cliques have an answer and equal names force adjacency -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

variable {H : Games} {e i j a b : ℕ}

theorem Games.clique_at (H : Games) (e) (u : Node (H.questions e) (H.answers e)) :
    H.clique (e,(number _ _ u).val) = (cliqueNumber u).val := by
  rcases u with _|⟨x,a⟩
  · rfl
  · have hn := (number_positive x a).ne'
    simp only [Games.clique,hn,↓reduceIte,H.question_index,cliqueNumber,Fin.val_succ]

theorem Games.clique_onto (H : Games) (e) (a) (ha : a < H.samples.m e) :
    ∃ i < (H.samples.table e).n, H.clique (e,i) = a := by
  let x : Fin (H.questions e + 1) := ⟨a,ha⟩
  have hs : Function.Surjective (cliqueNumber (m := H.questions e) (n := H.answers e)) := by
    intro j
    induction j using Fin.cases with
    | zero => exact ⟨none,rfl⟩
    | succ i => exact ⟨some (i,⟨0,(H.arena e).answers⟩),rfl⟩
  obtain ⟨u,hu⟩ := hs x
  exact ⟨_,(number _ _ u).isLt,(H.clique_at e u).trans (congrArg Fin.val hu)⟩

theorem Games.clique_edge (H : Games) (e) (i j : Fin (H.questions e*H.answers e+1))
    (hn : i.val ≠ j.val) (he : H.clique (e,i) = H.clique (e,j)) :
    (H.samples.table e).edge i j := by
  obtain ⟨u,rfl⟩ := (number (H.questions e) (H.answers e)).surjective i
  obtain ⟨v,rfl⟩ := (number (H.questions e) (H.answers e)).surjective j
  rw [H.clique_at,H.clique_at] at he
  change (label (H.arena e).graph (number _ _)).edge _ _
  apply (Graph.at_fin (U := label (H.arena e).graph (number _ _))
    (number _ _ u) (number _ _ v)).mpr
  rw [label_adj]
  have hne : u ≠ v := fun h => hn (by rw [h])
  have hL := Fin.ext he
  rcases u with _|⟨x,a⟩ <;> rcases v with _|⟨y,b⟩
  · exact (hne rfl).elim
  · exact ((Fin.succ_ne_zero _) hL.symm).elim
  · exact ((Fin.succ_ne_zero _) hL).elim
  · exact ⟨hne,.inl (.inl (Fin.succ_injective _ hL))⟩

end BoundaryDomains.Effective
