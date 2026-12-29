import Statement.Inverse.TerminalValues.BaseEdges

/-! # Separate private frames linked only through their distinguished axes -/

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

def Layout.anchor (C : Layout I J S L) (a : S) : Control I J S L :=
  .inr (a,.inl (C.aux a).root)

def Layout.edge (C : Layout I J S L) (x y : Control I J S L) : Prop :=
  (∃ u v, C.frame.edge u v ∧ x=.inl u ∧ y=.inl v) ∨
  (∃ a u v, (C.aux a).edge u v ∧ x=.inr (a,u) ∧ y=.inr (a,v)) ∨
  (∃ a i, i ≠ (C.tree a).base ∧ x=.inl ((C.tree a).neighbor i) ∧ y=C.anchor a) ∨
  ∃ a j, C.pin a=some j ∧ x=.inl (portName j true) ∧ y=C.anchor a

end BoundaryDomains.Free
