import Statement.Bounds.Binary.TreeData

/-! # Dominant sets of a finite family of strict orders -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

abbrev Label (I T : Type) := Finset T × Finset I

def low (u : I → T → L) (X : Finset T) (i : I) (x : T) : Prop :=
  ∀ y ∈ X, u i x ≤ u i y

def dominant (u : I → T → L) (X : Finset T) (C : Finset I) : Prop :=
  ∀ x, ∃ i ∈ C, low u X i x

def retained (u : I → T → L) (X : Finset T) (C : Finset I) : Prop :=
  ∀ x ∈ X, ∃ i ∈ C, low u X i x

def movable (u : I → T → L) (X : Finset T) (C : Finset I) (i : I) : Prop :=
  i ∈ C ∧ retained u X (C.erase i)

def cell (u : I → T → L) (P : Label I T) : Prop :=
  dominant u P.1 P.2 ∧ P.2.card = P.1.card

def face (u : I → T → L) (c : T → I) (a : I) (P : Label I T) : Prop :=
  dominant u P.1 P.2 ∧ P.2.card = P.1.card+1 ∧ a ∈ P.2 ∧ P.1.image c = P.2.erase a

def side (P Q : Label I T) : Prop :=
  (∃ x ∉ Q.1, P = (insert x Q.1,Q.2)) ∨ (∃ i ∈ Q.2, P = (Q.1,Q.2.erase i))

def choiceAt (u : I → T → L) (Y : Finset T) (D : Finset I) (i : I) (P : Label I T) : Prop :=
  cell u P ∧ ((P = (Y,D.erase i)) ∨
    ∃ x ∉ Y, P = (insert x Y,D) ∧ ¬∃ j ∈ D.erase i, low u Y j x)

end BoundaryDomains.Bounds.Preference
