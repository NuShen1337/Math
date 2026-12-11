import Theoretical.Tiling.TilingEncodingModel
import Theoretical.Rank.ActualRankEncodingModel
import Theoretical.Rank.GlobalRankEncodingModel

namespace NPOracle.GridTiling

open ThresholdEncoding (unary readUnary encodeNat readNat encodeTable readTable)

structure TilingInput where
  tiles : Nat
  side : Nat
  corner : Fin tiles
  horizontal : Fin tiles → Fin tiles → Bool
  vertical : Fin tiles → Fin tiles → Bool

def TilingInput.grid (I : TilingInput) : Instance I.side.size I.tiles :=
  ⟨I.side, (Nat.lt_size_self I.side).le, I.horizontal, I.vertical, I.corner⟩

/-- The tile count and corner label are unary, the two rule tables are explicit,
and the last field is the binary side length. -/
def encodeTilingInput (I : TilingInput) : List Bool :=
  unary I.tiles ++ unary I.corner.val ++ encodeTable I.horizontal ++ encodeTable I.vertical ++ encodeNat I.side

def readTilingInput (bits : List Bool) : Option TilingInput := do
  let (d, rest) ← readUnary bits
  let (corner, rows) ← readUnary rest
  if h : corner < d ∧ 2 * (d * d) ≤ rows.length then
    some ⟨d, readNat (rows.drop (2 * (d * d))), ⟨corner, h.1⟩, readTable rows, readTable (rows.drop (d * d))⟩
  else none

def TilingLanguage (bits : List Bool) : Prop :=
  ∃ I, readTilingInput bits = some I ∧ FullTiling I.grid

def reduceTiling (lastBit : Bool) (bits : List Bool) : List Bool :=
  match readTilingInput bits with
  | some I => encodedTiling I.grid lastBit
  | none => []

def encodedTilingSizeBound (w d : Nat) : Nat :=
  let q := queryCount w d
  q + 2 + 2 * (q * q) + (5 + q) * Shallow.outputSizeBound w d + (w + w + 2)

def encodeActualTiling {w d : Nat} (T : Instance w d) : List Bool :=
  ActualRankEncoding.encodeInstance (ActualRankEncoding.ofLastBit (thresholdInstance T true))

def reduceTilingActual (bits : List Bool) : List Bool :=
  match readTilingInput bits with
  | some I => encodeActualTiling I.grid
  | none => []

def globalTilingInstance {w d : Nat} (T : Instance w d) : GlobalRankEncoding.Instance where
  queries := queryCount w d
  signs := compileSigns (standardLayout w d)
  outputCircuit := BooleanCircuit.ofFormula (Shallow.outputFormula T)
  threshold := 2 * (T.side * T.side)

def encodeGlobalTiling {w d : Nat} (T : Instance w d) : List Bool :=
  GlobalRankEncoding.encodeInstance (globalTilingInstance T)

def reduceTilingGlobal (bits : List Bool) : List Bool :=
  match readTilingInput bits with
  | some I => encodeGlobalTiling I.grid
  | none => []

end NPOracle.GridTiling
