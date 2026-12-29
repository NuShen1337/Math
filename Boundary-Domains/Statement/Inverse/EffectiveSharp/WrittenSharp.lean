import Statement.Inverse.EffectiveSharp.RecordedPorts
import Statement.Inverse.EffectiveSharp.LocalEdges

/-! # The ordered test on a pair of occurrences -/

namespace BoundaryDomains.Compiler.SharpCode

variable {V J : Type} (L : J → Row V)
  [DecidableEq (Core L)] [DecidableEq (Trial L)]

def named : NamedSharp L → NamedSharp L → Bool
  | .inl x,.inl y => controlBit (tests L) x y
  | .inl x,.inr j => dataBit (Tsite L j) (Wsite L j) x
  | .inr _,_ => false

def directed (B : ℕ) (x y : Sharp L B) : Bool :=
  named L (name L B x) (name L B y)

end BoundaryDomains.Compiler.SharpCode
