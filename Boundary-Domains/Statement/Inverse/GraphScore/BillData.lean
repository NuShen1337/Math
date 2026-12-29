import Statement.Inverse.TestGraphs.ReadersData
import Statement.Inverse.Compiler.OccurrenceData

/-! # One finite list of charged cliques for each equation -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

abbrev RowCore (p : Row V) := Ref ⊕ (↥p.variables ⊕ Use p)

abbrev RowTrial (p : Row V) := Triangle ⊕ (Use p ⊕ Bool)

abbrev Bill (p : Row V) := ControlMark (RowCore p) (RowTrial p)

variable (L : J → Row V)

abbrev Stamp := Σ j, Bill (L j)

abbrev Light := Stamp L × Reader.Slot

def trialAt (j : J) : RowTrial (L j) → Trial L
  | .inl u => .inl u
  | .inr (.inl x) => .inr (.inl ⟨j,x⟩)
  | .inr (.inr s) => .inr (.inr (j,s))

def coreAt (j : J) : RowCore (L j) → Core L
  | .inl v => .inl v
  | .inr (.inl v) => .inr (.inl v.val)
  | .inr (.inr x) => .inr (.inr ⟨j,x⟩)

def holdAt (j : J) : Hold (RowCore (L j)) (RowTrial (L j)) → Hold (Core L) (Trial L)
  | .inl r => .inl (coreAt L j r)
  | .inr (k,a) => .inr (trialAt L j k,a)

def markAt (j : J) : Bill (L j) → Label L
  | .inl k => .inl (k.map (trialAt L j))
  | .inr (r,q) => .inr (holdAt L j r,q)

def entry (x : Stamp L) := (setup L).layout.label (markAt L x.1 x.2)

def occurrence (v : Light L) : Node L := entry L v.1 v.2

def wbase (p : Row V) : Bill p := .inl (some (.inr (.inr false)))

def amount [Fintype J] := Fintype.card (Stamp L)

end BoundaryDomains.Compiler
