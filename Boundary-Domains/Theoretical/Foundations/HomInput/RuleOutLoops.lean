import Theoretical.Foundations.HomInput.RowOrthogonality

/-! # A diagonal entry and its simple unsatisfiable substitute -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

theorem diagonal_obstruction (Y : Graph) (hk : diagonal k) :
    ¬assignment (relation k) Y.G.Adj := by
  obtain ⟨i,hi,he⟩ := hk
  let x : Fin k.unpair.1 := ⟨i,hi⟩
  rintro ⟨d,hd,P,hp,hs,h⟩
  have hz (a : Fin Y.n) : P x a = 0 :=
    (hp x a).idem.symm.trans (h x x he a a (fun h => h.ne rfl))
  have hn := hs x
  simp only [hz,sum_const_zero] at hn
  have hh := congrArg Matrix.rank hn
  rw [rank_zero,rank_one,Fintype.card_fin] at hh
  exact hd.ne hh

theorem clique_obstruction (Y : Graph) :
    ¬Attained.maps Y (Graph.clique (Y.n+1)) := by
  rintro ⟨d,hd,P,hp⟩
  have hl := (game_complete (game_fits hp)).mp hp
  have hc (a : Fin Y.n) : Reader.Clique (fun i => P (i,a)) := by
    exact ⟨fun _ => hp.proj _ _,fun i j h => hp.edge i j h a a (fun h => h.ne rfl)⟩
  have hb (a : Fin Y.n) : totalRank (fun i => P (i,a)) ≤ d := by
    rw [← (hc a).rank_total]
    exact (rank_le_card_height _).trans_eq (Fintype.card_fin _)
  rw [game_total] at hl
  unfold totalRank at hl
  rw [sum_comm,Fintype.card_fin] at hl
  have hu := hl.trans (sum_le_sum (s := univ) fun a _ => hb a)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self Y.n) hd).not_ge hu

end BoundaryDomains.HomInput
