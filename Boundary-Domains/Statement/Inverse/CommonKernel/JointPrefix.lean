import Statement.Inverse.CommonKernel.JointOccurrences
import Statement.Inverse.SharedReader.OutputData

/-! # Suffix products in application order, starting at the shared root -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

def runWord (X : Table V d) : Place L → Square d
  | none => 1
  | some t => Short.wordValue X ((letters t.2.1).drop t.2.2.val)

def original (X : Table V d) : Option V → Square d
  | none => 1
  | some i => X i

def action (X : Table V d) (t : Step L) :=
  if flip t then star (original X (signal t)) else original X (signal t)

def readSum (X : Table V d) (f : Expr V) :=
  ∑ c : Copy f, Free.signed (minus c) (Short.wordValue X (letters c))

end BoundaryDomains.Common
