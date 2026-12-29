import Statement.Inverse.SharedFrame.FrameNames

/-! # The edges incident with a reader and its shared fillers -/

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

structure Frame.Valid (f : Frame I J) (X : Label I J → R) : Prop where
  family : Family (axis X)
  groups : ∀ j p, Family (f.view X j p)
  absent : ∀ j p a i, i ∈ f.rest j → f.view X j p a * axis X i = 0
  linked : ∀ j, conflict (f.view X j)

def Frame.space (f : Frame I J) (X : Label I J → R) (j : J) :=
  1 - ∑ i ∈ f.rest j, axis X i

end BoundaryDomains.Free
