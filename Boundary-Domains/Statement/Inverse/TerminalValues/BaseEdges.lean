import Statement.Inverse.Calibration.ControlIdeal
import Statement.Inverse.TerminalValues.ExactPacking

/-! # Directed list of all edge tests within a frame -/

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

def Frame.edge (f : Frame I J) (x y : Label I J) : Prop :=
  (∃ i k, i ≠ k ∧ x=.inl i ∧ y=.inl k) ∨
  (∃ j p a b, a ≠ b ∧ x=f.key j p a ∧ y=f.key j p b) ∨
  (∃ j p a i, i ∈ f.rest j ∧ x=f.key j p a ∧ y=.inl i) ∨
  ∃ j k, k ∈ contacts ∧ ∃ s t u,
    x=f.key j k.row (position k.left s t) ∧ y=f.key j k.column (position k.right (!s) u)

def portName (j : J) (s : Bool) : Label I J := .inr (j,⟨.c₂,by decide⟩,false,s)

def Tree.neighbor (a : Tree f) (i : I) : Label I J :=
  if i∈a.keep then portName (a.via i) (a.bit i) else .inl i

end BoundaryDomains.Free
