import Statement.Inverse.EffectiveProgram.ProgramRows
import Statement.Inverse.EffectiveSharp.SharpCompiler
import Statement.Inverse.EffectiveCubic.CubicDiagram

/-! # Numbered graphs and integer offsets from a finite program -/

namespace BoundaryDomains.CodeGraph

open Compiler.SharpCode

def Rows.diagram (p : Rows) : Diagram :=
  output p.index (Equiv.refl _) p.table (2^240)

def Rows.countValue (p : Rows) : ℕ :=
  budget p.index (Equiv.refl _) p.table (2^240)

def Input.diagram (A : Input) := A.shorten.diagram

def Input.quota (A : Input) := A.shorten.countValue

def Input.cubic (A : Input) (r : ℕ) : Diagram × ℕ :=
  let X := A.diagram.cubic r
  (X.1, A.quota + X.2)

end BoundaryDomains.CodeGraph
