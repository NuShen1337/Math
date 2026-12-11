import Theoretical.Hierarchy.Toda.TodaPrefixQueryModel
import Theoretical.Hierarchy.Advice.RawParityAdviceModel

namespace NPOracle.TodaExistential.Word

open Quantifiers ThresholdEncoding BinaryResidue Polynomial

/-- Outermost block first. Each tag is followed by the unary block width.
The depth is a parameter of the language, so the matrix needs no separator. -/
def header : Quantifiers → List Bool
  | .done => []
  | .existsBits n rest => false :: (unary n ++ header rest)
  | .forallBits n rest => true :: (unary n ++ header rest)

def parseHeader : Nat → List Bool → Option (Quantifiers × List Bool)
  | 0, bits => some (.done, bits)
  | _ + 1, [] => none
  | d + 1, tag :: bits => do
    let (n, tail) ← readUnary bits
    let (qs, matrixBits) ← parseHeader d tail
    pure (if tag then .forallBits n qs else .existsBits n qs, matrixBits)

def order : (qs : Quantifiers) → Numbering (Inputs qs)
  | .done => .empty
  | .existsBits n rest | .forallBits n rest => (Numbering.fin n).join (order rest)

structure Instance where
  qs : Quantifiers
  body : UnboundedFormula (Fin (order qs).width)

def Instance.form (I : Instance) : UnboundedFormula (Inputs I.qs) :=
  I.body.renameInputs (order I.qs).index.symm

def encode (I : Instance) : List Bool := header I.qs ++ encodeFormula I.body

def parse (d : Nat) (word : List Bool) : Option Instance := do
  let (qs, matrixBits) ← parseHeader d word
  let (p, rest) ← readFormula (order qs).width matrixBits.length matrixBits
  if rest.isEmpty then some ⟨qs, p⟩ else none

noncomputable def truth (d : Nat) (word : List Bool) : Bool :=
  match parse d word with
  | none => false
  | some I => trueFor I.qs (matrix I.qs I.form)

def tapeSize (N : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 * rounds N * tapeSize N d + 18 * (N + 3) * (N + 2) * (N + 1)

noncomputable def coinPolynomial : Nat → Polynomial Nat
  | 0 => 0
  | d + 1 => 2 * (8 * (X + 4)) * coinPolynomial d + 18 * (X + 3) * (X + 2) * (X + 1)

def noQuery : List Bool := encodeParityCircuit ⟨0, BooleanCircuit.constant 0 false⟩

/-- All words of a fixed length draw equally many coins. Unused suffix
bits never enter the generated query. Malformed words give a valid NO instance. -/
def reduce {cap : Nat} (d : Nat) (word : List Bool) (coins : Transcript cap) :
    List Bool :=
  match parse d word with
  | none => noQuery
  | some I =>
    if h : (coinOrder I.qs).width ≤ cap then
      prefixQuery I.qs I.form (padCoinPrefix h coins)
    else noQuery

end NPOracle.TodaExistential.Word
