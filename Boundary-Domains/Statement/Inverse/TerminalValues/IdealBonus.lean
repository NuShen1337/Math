import Statement.Inverse.TerminalValues.CopyNames

/-! # Terminal values conditional on an ideal control table -/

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

variable [Fintype J] [Fintype S] [Fintype L] [Fintype V] [Algebra ℂ R]

def Terminals.bonuses (A : Terminals I J S V) (C : Layout I J S L) (D : Scale R) : Set ℝ :=
  {x | ∃ X Z, C.Ideal D X ∧ Packed A.graph.Adj Z ∧ A.contactsOK C X Z ∧
    A.fee (fun v => D.tr (Z v))=x}

end BoundaryDomains.Free
