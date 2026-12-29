import Statement.Inverse.CommonKernel.JointLabels
import Statement.Inverse.Calibration.ControlIdeal

/-! # Reference triangles, four-coordinate copies and signed columns -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

def keep : Probe L → Finset (Location L)
  | .inl p => {anchor L,hub L,pos p}
  | .inr (.inl t) => {anchor L,hub L,pos (fromPlace t),pos (toPlace t)}
  | .inr (.inr j) => insert (anchor L) (ends L j)

def prev : Probe L → Location L → Location L
  | .inl _,_ => anchor L
  | .inr (.inl t),i => if i=pos (toPlace t) then hub L else anchor L
  | .inr (.inr _),_ => anchor L

def through : Probe L → Location L → Wire L
  | .inl p,i => if i=hub L then primary L none else front p
  | .inr (.inl t),i => if i=hub L then primary L (signal t)
    else if i=pos (toPlace t) then rear (toPlace t) else front (fromPlace t)
  | .inr (.inr _),i => front (frontName i)

def bit : Probe L → Location L → Bool
  | .inl _,_ => true
  | .inr (.inl _),_ => true
  | .inr (.inr _),i => !(negAt i)

def height (a : Probe L) (i : Location L) : ℕ :=
  if i=anchor L then 0 else if prev a i=anchor L then 1 else 2

abbrev Chassis (L : J → Expr V) := Free.Frame (Location L) (Wire L)

abbrev Design (L : J → Expr V) := Free.Layout (Location L) (Wire L) (Probe L) (Wire L)

abbrev Labeling (L : J → Expr V) := Control (Location L) (Wire L) (Probe L) (Wire L)

end BoundaryDomains.Common
