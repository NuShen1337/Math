import Statement.Inverse.Calibration.PathTree

/-! # The axis or signed graph used at a calibration step -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable {f : Frame I J}

def Frame.outputAt [Algebra ℂ R] (f : Frame I J) (F : I → R) (M : J → R) (j : J) (s : Bool) :=
  port (F (f.src j)) (F (f.tgt j)) (M j) s

def Tree.check (a : Tree f) (F : I → R) (Y : J → Bool → R) (i : I) :=
  if i∈a.keep then (if i=a.base then 0 else Y (a.via i) (a.bit i)) else F i

def Tree.Obeys (a : Tree f) (F : I → R) (Y : J → Bool → R) (X : R) : Prop :=
  ∀ i, a.check F Y i * X = 0

def Tree.joinMap (a : Tree f) (F : I → R) (M : J → R) (j : J) :=
  a.atAxis F M (f.tgt j) * star (a.atAxis F M (f.src j))

end BoundaryDomains.Free
