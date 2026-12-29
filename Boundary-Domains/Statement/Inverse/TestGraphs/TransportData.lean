import Statement.Inverse.TestGraphs.ReferenceData
import Statement.Inverse.TestGraphs.SystemData

/-! # One occurrence for every nonconstant step and one reader per variable -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

abbrev Use (p : Row V) := {x : Step p // (source (p.letter x)).isSome}

def Row.var (p : Row V) (x : Use p) : V := (source (p.letter x.1)).get x.2

def Row.copy (p : Row V) (x : Use p) := p.directed x.1

def Row.copySupport (p : Row V) (x : Use p) : Finset Axis :=
  {1,2,(p.copy x).src,(p.copy x).dst}

def Row.variables (p : Row V) : Finset V := Finset.univ.image p.var

def between (i j : Axis) : Finset Ref :=
  if h : i ≠ j then {pairRef i j h} else ∅

abbrev Copies (L : J → Row V) := Σ j, Use (L j)

abbrev Core (L : J → Row V) := Ref ⊕ V ⊕ Copies L

abbrev Trial (L : J → Row V) := Triangle ⊕ Copies L ⊕ (J × Bool)

variable (L : J → Row V)

def readerPair : Core L → AxisPair
  | .inl v => ordered v
  | .inr (.inl _) => primary
  | .inr (.inr x) => (L x.1).copy x.2

def trialSupport : Trial L → Finset Axis
  | .inl u => u.support
  | .inr (.inl x) => (L x.1).copySupport x.2
  | .inr (.inr (j,false)) => (L j).path
  | .inr (.inr (j,true)) => (L j).ends

def Wsite (j : J) : Trial L := .inr (.inr (j,false))

def Tsite (j : J) : Trial L := .inr (.inr (j,true))

def loadReader (U : V → Forms.Frame m) : Core L → Forms.Frame m
  | .inl _ => 1
  | .inr (.inl v) => U v
  | .inr (.inr x) => U ((L x.1).var x.2)

end BoundaryDomains.Compiler
