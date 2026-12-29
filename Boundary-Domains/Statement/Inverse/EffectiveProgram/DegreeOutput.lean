import Statement.Inverse.EffectiveProgram.TapeProgram
import Statement.Inverse.EffectiveProgram.ApplyCompiler
import Statement.Inverse.Specialize.StaticCommand
import Statement.Inverse.Neutral.NeutralData
import Statement.Inverse.EffectiveSwitch.InputSwitch
import Statement.Inverse.EffectiveLayers.NumberedUnion

/-! # A finite graph algorithm with two enumerator inputs -/

namespace BoundaryDomains.CodeGraph

open Counter

def clockInput (α : ℚ) := fromExpr (Clock.neutral (1-α).den (1-α).num.toNat)

def assemble (A B : Input) (α : ℚ) (r : ℕ) : Diagram × ℕ :=
  let N := clockInput α
  A.arithmetic.diagram.layers B.limiting.diagram N.diagram
    A.arithmetic.quota B.limiting.quota N.quota r

def degreeGraph (P : Template) (e f : ℕ) (α : ℚ) (r : ℕ) : Diagram × ℕ :=
  assemble (tape (P.atIndex e) false) (tape (P.atIndex f) false) α r

end BoundaryDomains.CodeGraph
