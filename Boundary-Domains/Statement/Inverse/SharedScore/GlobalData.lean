import Statement.Inverse.Repair.ChargesData

/-! # The scoring convention of Volume I, counting each control clique once -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable (L : J → Row V)

abbrev SingleControl := Label L × Reader.Slot

variable [Fintype J]

abbrev GlobalGraph := (Fin (primaryWeight J) × SingleControl L) ⊕ (J × Axis)

def singleOccurrence (w : SingleControl L) := (setup L).layout.label w.1 w.2

def globalName : GlobalGraph L → NamedSharp L
  | .inl (_,w) => .inl (singleOccurrence L w)
  | .inr (j,_) => .inr j

def globalEdge : GlobalGraph L → GlobalGraph L → Prop :=
  byOccurrence (sharpEdge L) (globalName L)

variable [Fintype V]

def globalLoss (P : Table (Node L) d) := ∑ b, markLost (setup L).layout P b

def globalQuota := primaryWeight J * Fintype.card (Label L) + Fintype.card J

end BoundaryDomains.Compiler
