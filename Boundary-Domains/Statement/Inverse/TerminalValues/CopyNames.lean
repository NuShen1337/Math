import Statement.Inverse.TerminalValues.TerminalDesign

/-! # An independent copy for every occurrence and every unit of weight -/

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

abbrev Frame.Occ (f : Frame I J) :=
  I ⊕ (Σ j : J, Extra × (Answer ⊕ ↥(f.rest j)))

def Frame.label (f : Frame I J) : f.Occ → Label I J
  | .inl i => .inl i
  | .inr ⟨j,p,.inl a⟩ => f.key j p.val a
  | .inr ⟨_,_,.inr i⟩ => .inl i.val

abbrev Layout.Occ (C : Layout I J S L) :=
  C.frame.Occ ⊕ (Σ a, (C.aux a).Occ)

def Layout.label (C : Layout I J S L) : C.Occ → Control I J S L
  | .inl u => .inl (C.frame.label u)
  | .inr ⟨a,u⟩ => .inr (a,(C.aux a).label u)

abbrev Terminals.Copies (A : Terminals I J S V) (C : Layout I J S L) (B : ℕ) :=
  (Fin B × C.Occ) ⊕ (Σ v, Fin (A.weights v))

def Terminals.name (A : Terminals I J S V) (C : Layout I J S L) (B : ℕ) :
    A.Copies C B → Node I J S L V
  | .inl (_,u) => .inl (C.label u)
  | .inr ⟨i,_⟩ => .inr i

def Terminals.arc (A : Terminals I J S V) (C : Layout I J S L) (B : ℕ)
    (x y : A.Copies C B) : Prop := A.relation C (A.name C B x) (A.name C B y)

end BoundaryDomains.Free
