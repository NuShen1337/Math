import Statement.Inverse.SharedFrame.FrameCost

/-! # Ideal coordinates on a frame -/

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

structure Frame.Maps (f : Frame I J) (F : I → R) (U : J → R) : Prop where
  move : ∀ j, Between (F (f.src j)) (F (f.tgt j)) (U j)

structure Balanced (D : Scale R) (F : I → R) : Prop extends Family F where
  full : ∑ i, F i = 1
  amount : ∀ i, Fintype.card I * D.tr (F i) = 1

structure Frame.Ideal [Fintype J] [Algebra ℂ R] (f : Frame I J) (D : Scale R)
    (X : Label I J → R) (U : J → R) : Prop extends f.Valid X where
  axes : Balanced D (axis X)
  maps : f.Maps (axis X) U
  graphs : ∀ j s, socket X j s = port (axis X (f.src j)) (axis X (f.tgt j)) (U j) s
  full : f.loss D X = 0

end BoundaryDomains.Free
