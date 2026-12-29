import Statement.Inverse.Calibration.TestLayout

/-! # Shared controls and exposed labels -/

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

abbrev Control (I J S L : Type) := Label I J ⊕ (S × Label I L)

abbrev OpenName (I J S : Type) := I ⊕ (J × Bool) ⊕ S

def main (X : Control I J S L → R) : Label I J → R := fun u => X (.inl u)

def side (X : Control I J S L → R) (a : S) : Label I L → R := fun u => X (.inr (a,u))

def Layout.test (C : Layout I J S L) (X : Control I J S L → R) (a : S) :=
  axis (side X a) (C.aux a).root

def Layout.exposed (C : Layout I J S L) : OpenName I J S → Control I J S L
  | .inl i => .inl (.inl i)
  | .inr (.inl (j,s)) => .inl (.inr (j,⟨.c₂,by decide⟩,false,s))
  | .inr (.inr a) => .inr (a,.inl (C.aux a).root)

def Layout.fee [Fintype I] [Fintype J] [Fintype S] [Fintype L]
    (C : Layout I J S L) (w : Control I J S L → ℝ) :=
  C.frame.score (main w) + ∑ a, (C.aux a).score (side w a)

def controlSize (J S L : Type) [Fintype J] [Fintype S] [Fintype L] : ℕ :=
  frameSize J + Fintype.card S * frameSize L

def Layout.deficit [Fintype I] [Fintype J] [Fintype S] [Fintype L]
    (C : Layout I J S L) (D : Scale R) (X : Control I J S L → R) : ℝ :=
  controlSize J S L - C.fee (fun u => D.tr (X u))

end BoundaryDomains.Free
