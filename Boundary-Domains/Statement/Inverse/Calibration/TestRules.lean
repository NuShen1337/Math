import Statement.Inverse.Calibration.ControlLabels

/-! # Test edges and bounds on the named vertices -/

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

variable [Fintype I]

structure Layout.Valid (C : Layout I J S L) (X : Control I J S L → R) : Prop where
  base : C.frame.Valid (main X)
  extra : ∀ a, (C.aux a).Valid (side X a)
  checks : ∀ a, (C.tree a).Obeys (axis (main X)) (socket (main X)) (C.test X a)
  last : ∀ a j, C.pin a = some j → socket (main X) j true * C.test X a = 0

structure Layout.Near [Algebra ℂ R] (C : Layout I J S L) (D : Scale R) (δ b : ℝ)
    (X : Control I J S L → R) (F : I → R) (M : J → R) : Prop where
  balanced : Balanced D F
  maps : C.frame.Maps F M
  axes : ∀ i, D.Close b (axis (main X) i) (F i)
  graphs : ∀ j s, D.Close b (socket (main X) j s) (C.frame.outputAt F M j s)
  trial : ∀ a i, D.tr (F i) ≤ D.tr (C.test X a) + 107*δ ∧ D.tr (C.test X a) ≤ D.tr (F i) + 107*δ

def Layout.Agreement (C : Layout I J S L) (k : ℕ) (F : I → R) (M : J → R) : Prop :=
  ∀ a j, C.pin a = some j → C.depth j < k → M j = (C.tree a).joinMap F M j

end BoundaryDomains.Free
