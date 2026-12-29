import Statement.Inverse.CommonKernel.FrameColumns

/-! # The maps on a calibrated frame and its free variables -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

def ref : Location L → Wire L
  | .inl i => if i = 1 then primary L none else dead L
  | .inr p => front p

def gate (X : Table V d) : Wire L → Square d
  | .inl v => original X v
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr t))) => original X (signal t)

variable [Fintype J] (C : Columns L D d)

def Columns.reader (X : Table V d) (r : Wire L) := C.bridge (src r) (dst r) (gate X r)

def Columns.extract (M : Wire L → Square D) (v : V) :=
  (C.col (hub L))ᴴ * M (primary L (some v)) * C.col (anchor L)

end BoundaryDomains.Common
