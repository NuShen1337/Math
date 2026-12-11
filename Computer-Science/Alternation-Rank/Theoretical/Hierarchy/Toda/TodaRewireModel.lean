import Theoretical.Hierarchy.Toda.TodaUniformModel

namespace NPOracle.TodaExistential.Emit.Rewire

open BitEmit ThresholdEncoding

/-- Tags have length three. Fan-ins are copied verbatim. An input tag
emits its new address and the scanner skips the old unary address. -/
inductive Phase
  | tag | second (a : Bool) | third (a b : Bool) | fanIn | skip
  deriving DecidableEq, Fintype

def next : Phase → Bool → Phase
  | .tag, a => .second a
  | .second a, b => .third a b
  | .third true _, _ => .fanIn
  | .third false true, false => .skip
  | .third false _ , _ => .tag
  | .fanIn, b => if b then .fanIn else .tag
  | .skip, b => if b then .skip else .tag

def test (flag : Phase → Bool) : BitStream.Table :=
  ⟨Phase, inferInstance, .tag, fun p b => (next p b, none), fun p => some (flag p)⟩

def emit (g : Nat → Nat) (p : Phase) (b : Bool) (tail : List Bool) : List Bool :=
  if p = .skip then []
  else if p = .third false true then
    if b then [b] else [false] ++ unary (g (indexOnes.apply false tail).length)
  else [b]

def run (g : Nat → Nat) (p : Phase) : List Bool → List Bool
  | [] => []
  | b :: w => emit g p b w ++ run g (next p b) w

end NPOracle.TodaExistential.Emit.Rewire
