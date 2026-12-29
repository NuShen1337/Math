import Statement.Inverse.TestGraphs.ReadersData

/-! # The intended coordinates of the four kinds of test -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

def tuple (U : V → Forms.Frame m) : Table V m := fun v => (U v).val

def three (u : Triangle) (m : ℕ) (i : Axis) : Square m :=
  if i ∈ u.support then 1 else 0

def four (p : Row V) (x : Use p) (U : V → Forms.Frame m) (i : Axis) : Square m :=
  if i ∈ p.copySupport x then
    if i = 2 ∨ i = (p.copy x).dst then (U (p.var x)).val else 1
  else 0

def script : Trial L → Axis → Square m
  | .inl u => three u m
  | .inr (.inl x) => four (L x.1) x.2 U
  | .inr (.inr (j,false)) => (L j).trail (tuple U)
  | .inr (.inr (j,true)) => (L j).signs m

def tracked (Z : Axes d m) (u : Trial L) :=
  normalized (trialSupport L u).card (stack Z (script L U u))

def obey (Y : Axis → Square m) (w : Core L × Bool) : Prop :=
  Y (readerPair L w.1).dst =
    -(Reader.flip w.2 (loadReader L U w.1).val * Y (readerPair L w.1).src)

end BoundaryDomains.Compiler
