import Statement.Inverse.Calibration.TestRules

/-! # Full frames with coherent columns and all pin identities -/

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

variable [Fintype I] [Fintype J] [Fintype S] [Fintype L] [Algebra ℂ R]

structure Layout.Ideal (C : Layout I J S L) (D : Scale R) (X : Control I J S L → R) : Prop where
  valid : C.Valid X
  core : ∃ M, C.frame.Ideal D (main X) M ∧ C.Agreement C.levels (axis (main X)) M ∧
    ∀ a, C.test X a = (C.tree a).projection (axis (main X)) M
  sides : ∀ a, ∃ N, (C.aux a).Ideal D (side X a) N
  full : C.deficit D X = 0

end BoundaryDomains.Free
