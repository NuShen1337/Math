import Statement.Inverse.Calibration.DecodedData

/-! # Changing the coordinates on each axis -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

def Decoded.rotate (Y : Decoded L m) (D : Axis → Forms.Frame m) (v : Core L) : Forms.Frame m :=
  star (D (readerPair L v).dst) * Y.maps v * D (readerPair L v).src

def Decoded.reference (Y : Decoded L m) (i : Axis) : Forms.Frame m :=
  if hi : 0 < i then Y.maps (.inl ⟨(0,i),hi⟩) else 1

def Decoded.var (Y : Decoded L m) (v : V) : Forms.Frame m := Y.maps (.inr (.inl v))

def Decoded.block (Y : Decoded L m) (u : Trial L) (i : Axis) :=
  coord Y.axes (Y.test u) i

def Calibrated (Y : Decoded L m) : Prop :=
  ∀ v : Ref, v.val.1 = 0 → (Y.maps (.inl v)).val = 1

end BoundaryDomains.Compiler
