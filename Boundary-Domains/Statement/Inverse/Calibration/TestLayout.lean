import Statement.Inverse.Calibration.TreeLink

/-! # Acyclic calibration of further readers and full signed columns -/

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

/-- A test without a pin is a full column. A pin adds a last edge
to a reader whose map is determined by the previously read coordinates. -/
structure Layout (I J S L : Type) where
  frame : Frame I J
  aux : S → Frame I L
  tree : S → Tree frame
  pin : S → Option J
  uniquePin : ∀ a b j, pin a = some j → pin b = some j → a=b
  ends : ∀ a j, pin a = some j →
    frame.src j ∈ (tree a).keep ∧ frame.tgt j ∈ (tree a).keep
  depth : J → ℕ
  prior : ∀ a j, pin a = some j → ∀ i ∈ (tree a).keep,
    i ≠ (tree a).base → depth ((tree a).via i) < depth j

def Layout.levels [Fintype J] (C : Layout I J S L) := univ.sup C.depth + 1

def fixCost (n : ℕ) : ℕ → ℕ
  | 0 => 42120
  | k+1 => fixCost n k + 2*(107+(n+1)*fixCost n k)

def Layout.cost [Fintype I] [Fintype J] (C : Layout I J S L) : ℕ :=
  107 + (2*Fintype.card I+1)*fixCost (Fintype.card I) C.levels

end BoundaryDomains.Free
