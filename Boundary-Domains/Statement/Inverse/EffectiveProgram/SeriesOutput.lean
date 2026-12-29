import Statement.Inverse.EffectiveProgram.ApplyCompiler
import Statement.Inverse.EffectiveProgram.TapeProgram

/-! # Graph and offset from the finite printer -/

namespace BoundaryDomains.CodeGraph

open Counter

def seriesGraph (p : Cmd) (r : ℕ) : Diagram × ℕ := (tape p true).cubic r

end BoundaryDomains.CodeGraph
