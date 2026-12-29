import Statement.Inverse.SharedFrame.FrameEdges

/-! # Total occurrence counts and missing trace -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Fintype I]

def Frame.points (f : Frame I J) (w : Label I J → ℝ) (j : J) (p : Prompt) : ℝ :=
  (∑ a, w (f.key j p a)) + ∑ i ∈ f.rest j, w (.inl i)

def Frame.score [Fintype J] (f : Frame I J) (w : Label I J → ℝ) : ℝ :=
  (∑ i, w (.inl i)) + ∑ j, ∑ p : Extra, f.points w j p.val

def frameSize (J : Type) [Fintype J] : ℕ := 1 + Fintype.card J * Fintype.card Extra

def Frame.loss [Fintype J] (f : Frame I J) (D : Scale R) (X : Label I J → R) : ℝ :=
  frameSize J - f.score (fun u => D.tr (X u))

end BoundaryDomains.Free
