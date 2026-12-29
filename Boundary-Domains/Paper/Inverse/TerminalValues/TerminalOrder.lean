import Paper.Inverse.TerminalValues.TerminalMaximum
import Theoretical.Inverse.TerminalValues.MatrixValue

/-! # The terminal optimum at every physical order Nd -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L H : Type} {F G : I → R} {b : ℝ}
variable {f : Frame I J} {M N : J → R} {Y : J → Bool → R} {v : I → R}
variable [Fintype I] {C : Layout I J S L} {X : Control I J S L → R}

variable [Fintype J] [Fintype S] [Fintype L] [Fintype V]
variable {A : Terminals I J S V} {B : ℕ} {H : SimpleGraph (A.Copies C B)}

theorem terminal_order (hn : 4 ≤ Fintype.card I) (hb : C.cost*A.bill < B)
    (he : ∀ x y, H.Adj x y ↔ A.arc C B x y ∨ A.arc C B y x) (hd : 0 < d) :
    ∃ D : Scale (Square (Fintype.card I*d)), D.tr = matrixTr _ ∧
      IsGreatest (A.bonuses C D)
        (optimum .complex H.Adj (Fintype.card I*d) 0 - (B:ℝ)*controlSize J S L) := by
  have hm : 1 ≤ Fintype.card I := by omega
  obtain ⟨D,hD,_⟩ := matrix_model (Nat.mul_pos hm hd)
  obtain ⟨P,hp,hu⟩ := matrix_axis hm hd
  rw [← hD] at hu
  exact ⟨D,hD,Terminals.ideal_value D hb he hp hu (matrix_maximum _ D hD)⟩

end BoundaryDomains.Free
