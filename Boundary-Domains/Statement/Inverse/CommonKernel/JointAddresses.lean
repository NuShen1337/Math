import Statement.Inverse.CommonKernel.JointOccurrences

/-! # Two calibration axes, one unused axis and the coordinates of all paths -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

abbrev Location (L : J → Expr V) := Fin 3 ⊕ Place L

def anchor (L : J → Expr V) : Location L := .inl 0

def hub (L : J → Expr V) : Location L := .inl 1

def spare (L : J → Expr V) : Location L := .inl 2

def pos (a : Place L) : Location L := .inr a

def endAt (L : J → Expr V) (j : J) (c : Copy (L j)) := pos (some (final L j c))

def ends (L : J → Expr V) (j : J) : Finset (Location L) :=
  Finset.univ.image (endAt L j)

def negAt : Location L → Bool
  | .inl _ => false
  | .inr none => false
  | .inr (some t) => minus t.2.1

def frontName : Location L → Place L
  | .inl _ => none
  | .inr a => a

end BoundaryDomains.Common
