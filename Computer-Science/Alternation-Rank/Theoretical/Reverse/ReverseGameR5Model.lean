import Theoretical.Reverse.ReverseGameComplexityModel

namespace NPOracle.ReverseGame

open ThresholdEncoding SATQueryCertificate BitEmit

/-- Bit-decision language for `f` with unary-encoded bit index: `frame inst (unary j)` where
bit `j` (0 = LSB) of the canonical big-endian value `f inst` is `1`. -/
def bitAtUnary (f : List Bool → List Bool) (w : List Bool) : Prop :=
  match readFrame w with
  | some (inst, jU) =>
    match readUnary jU with
    | some (j, []) => testBitBigEndian (f inst) j = true
    | _ => False
  | none => False

/-- Bit-decision language for `f` with binary-encoded (big-endian) bit index `frame inst jB`. -/
def bitAtBinary (f : List Bool → List Bool) (w : List Bool) : Prop :=
  match readFrame w with
  | some (inst, jB) => testBitBigEndian (f inst) (readNat jB) = true
  | none => False

def bitA : List Bool → Prop := bitAtUnary exactGlobalRank
def bitR : List Bool → Prop := bitAtUnary exactActualRank
def bitMu : List Bool → Prop := bitAtUnary exactMinRank

def bitABinary : List Bool → Prop := bitAtBinary exactGlobalRank
def bitRBinary : List Bool → Prop := bitAtBinary exactActualRank
def bitMuBinary : List Bool → Prop := bitAtBinary exactMinRank

/-- Parity (LSB, `j = 0`) languages of `A(G, g)`, `R_G(F; g)`, and `μ(F; g)`. -/
def lowestBitA (w : List Bool) : Prop := bitA (frame w (unary 0))
def lowestBitR (w : List Bool) : Prop := bitR (frame w (unary 0))
def lowestBitMu (w : List Bool) : Prop := bitMu (frame w (unary 0))

end NPOracle.ReverseGame
