import Statement.Inverse.EffectiveProgram.NumberedProgram
import Statement.Inverse.EffectiveProgram.BlockEncoding
import Statement.Inverse.Printer.ActData
import Statement.Inverse.Timetable.PricingData

/-! # A counter program gives a finite rational input and a discount -/

namespace BoundaryDomains.CodeGraph

open Controller Counter Program

def tape (p : Cmd) (g : Bool) : Input := by
  letI := memoryEncoding p
  letI := Encodable.decidableEqOfEncodable (CPU p)
  exact fromExpr (device (Counter.engine p) (emit g (tag p)))

def discount (p : Cmd) (g : Bool) : ℚ := by
  letI := memoryEncoding p
  letI := Encodable.decidableEqOfEncodable (CPU p)
  exact (unitPrice (Counter.engine p) (emit g (tag p)))^2

end BoundaryDomains.CodeGraph
