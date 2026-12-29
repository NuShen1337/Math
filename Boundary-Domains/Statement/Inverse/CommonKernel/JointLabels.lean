import Statement.Inverse.CommonKernel.JointAddresses
import Statement.Inverse.SharedFrame.FrameNames

/-! # Labels and endpoints of the common frame -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

abbrev Wire (L : J → Expr V) := Option V ⊕ Unit ⊕ Place L ⊕ Place L ⊕ Step L

abbrev Probe (L : J → Expr V) := Place L ⊕ Step L ⊕ J

def primary (L : J → Expr V) (v : Option V) : Wire L := .inl v

def dead (L : J → Expr V) : Wire L := .inr (.inl ())

def front (p : Place L) : Wire L := .inr (.inr (.inl p))

def rear (p : Place L) : Wire L := .inr (.inr (.inr (.inl p)))

def path (t : Step L) : Wire L := .inr (.inr (.inr (.inr t)))

def src : Wire L → Location L
  | .inl _ => anchor L
  | .inr (.inl _) => anchor L
  | .inr (.inr (.inl _)) => anchor L
  | .inr (.inr (.inr (.inl _))) => hub L
  | .inr (.inr (.inr (.inr t))) => pos (fromPlace t)

def dst : Wire L → Location L
  | .inl _ => hub L
  | .inr (.inl _) => spare L
  | .inr (.inr (.inl p)) => pos p
  | .inr (.inr (.inr (.inl p))) => pos p
  | .inr (.inr (.inr (.inr t))) => pos (toPlace t)

def extra (w : Wire L) : Bool → Location L :=
  match w with
  | .inl _ => fun b => if b then pos none else spare L
  | .inr (.inl _) => fun b => if b then pos none else hub L
  | .inr (.inr (.inl _)) => fun b => if b then spare L else hub L
  | .inr (.inr (.inr (.inl _))) => fun b => if b then spare L else anchor L
  | .inr (.inr (.inr (.inr _))) => fun b => if b then hub L else anchor L

def slots (w : Wire L) : Bool × Bool → Location L
  | (false,false) => src w
  | (true,false) => dst w
  | (b,true) => extra w b

def depth : Wire L → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 2

def pin : Probe L → Option (Wire L)
  | .inl p => some (rear p)
  | .inr (.inl t) => some (path t)
  | .inr (.inr _) => none

end BoundaryDomains.Common
