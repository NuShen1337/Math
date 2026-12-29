import Statement.Foundations.TwoPlayers.TwoLists
import Theoretical.Foundations.GameCoding.FiniteRead

/-! # Natural-number codes for the separated question lists -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem Games.joined_weight_at (H : Games) (e : ℕ)
    (x y : Fin (H.questions e + H.questions e)) :
    H.separatePlayers.weight e x y =
      if x.val < H.questions e ∧ H.questions e ≤ y.val then H.weight e x (y.val-H.questions e)
      else 0 := by
  rw [H.separatePlayers.weight_at e x y]
  cases x using Fin.addCases <;> cases y using Fin.addCases <;>
    simp only [separatePlayers,joinedQuestions,Fin.addCases_left,Fin.addCases_right,
      Fin.val_castAdd,Fin.val_natAdd] <;>
    simp [Games.weight]

theorem Games.joined_weight (H : Games) (e i j : ℕ) :
    H.separatePlayers.weight e i j =
      if i < H.questions e ∧ H.questions e ≤ j ∧ j < H.questions e + H.questions e then
        H.weight e i (j-H.questions e) else 0 := by
  by_cases hi : i < H.questions e + H.questions e
  · by_cases hj : j < H.questions e + H.questions e
    · simpa only [hj,and_true] using H.joined_weight_at e ⟨i,hi⟩ ⟨j,hj⟩
    simp [Games.weight,separatePlayers,hj]
  have hu : ¬i < H.questions e := by omega
  simp [Games.weight,separatePlayers,hi,hu]

theorem Games.joined_bad_at (H : Games) (e : ℕ)
    (x y : Fin (H.questions e + H.questions e)) (u v : Fin (H.answers e)) :
    H.separatePlayers.bad e x y u v ↔ x.val < H.questions e ∧ H.questions e ≤ y.val ∧
      H.bad e x (y.val-H.questions e) u v := by
  rw [H.separatePlayers.bad_at e x y u v]
  cases x using Fin.addCases <;> cases y using Fin.addCases <;>
    simp only [separatePlayers,joinedQuestions,Fin.addCases_left,Fin.addCases_right,
      Fin.val_castAdd,Fin.val_natAdd] <;>
    simp [H.bad_at]

theorem Games.joined_bad (H : Games) (e i j u v : ℕ) :
    H.separatePlayers.bad e i j u v ↔
    (i < H.questions e ∧ H.questions e ≤ j ∧ j < H.questions e + H.questions e) ∧
      H.bad e i (j-H.questions e) u v := by
  constructor
  · rintro ⟨hi,hj,hu,hv,h⟩
    obtain ⟨hx,hy,hb⟩ := (H.joined_bad_at e ⟨i,hi⟩ ⟨j,hj⟩ ⟨u,hu⟩ ⟨v,hv⟩).mp
      ⟨hi,hj,hu,hv,h⟩
    exact ⟨⟨hx,hy,hj⟩,hb⟩
  rintro ⟨⟨hx,hy,hj⟩,hb⟩
  have hb' := hb
  obtain ⟨_,_,hu,hv,_⟩ := hb'
  exact (H.joined_bad_at e ⟨i,by omega⟩ ⟨j,hj⟩ ⟨u,hu⟩ ⟨v,hv⟩).mpr ⟨hx,hy,hb⟩

end BoundaryDomains.Effective
