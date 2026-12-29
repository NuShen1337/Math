import Statement.Inverse.AlgebraicInput.CertifiedList
import Statement.Inverse.EffectiveProgram.DegreeOutput

/-! # Direct graph construction from two rational isolating data sets -/

namespace BoundaryDomains.Isolator

def diagram (A B : Data) (ha : Terminates (bracket A)) (hb : Terminates (bracket B))
    (α : ℚ) (r : ℕ) : CodeGraph.Diagram × ℕ :=
  CodeGraph.assemble (program A ha) (program B hb) α r

end BoundaryDomains.Isolator
