import Statement.Inverse.SharedReader.PanelData
import Statement.Inverse.SharedReader.OutputData

/-! # One frame and its readers, with fresh names after the first row -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

abbrev Extra := { p : Prompt // p ≠ .r₁ }

abbrev Label (I J : Type) := I ⊕ (J × Extra × Answer)

structure Frame (I J : Type) where
  root : I
  slots : J → Answer ↪ I
  cover : ∀ i, i ≠ root → ∃ j, slots j (false,false) = root ∧ slots j (true,false) = i

def Frame.src (f : Frame I J) (j : J) := f.slots j (false,false)

def Frame.tgt (f : Frame I J) (j : J) := f.slots j (true,false)

def Frame.rest [Fintype I] (f : Frame I J) (j : J) :=
  univ \ (univ.map (f.slots j))

def Frame.key (f : Frame I J) (j : J) (p : Prompt) (a : Answer) : Label I J :=
  if h : p = .r₁ then .inl (f.slots j a) else .inr (j,⟨p,h⟩,a)

def Frame.view (f : Frame I J) (X : Label I J → R) (j : J) : Board R :=
  fun p a => X (f.key j p a)

def axis (X : Label I J → R) : I → R := fun i => X (.inl i)

def socket (X : Label I J → R) (j : J) (s : Bool) : R :=
  X (.inr (j,⟨.c₂,by decide⟩,false,s))

end BoundaryDomains.Free
