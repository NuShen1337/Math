import Theoretical.Machines.Circuits.UnboundedFormulaModel
import Theoretical.Machines.Core.VerifierModel
import Theoretical.Witness.FinalOutputModel
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Size

namespace NPOracle.ThresholdEncoding

def unary (n : Nat) : List Bool := List.replicate n true ++ [false]

def readUnary : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map fun (n, suffix) => (n + 1, suffix)

def encodeNat (n : Nat) : List Bool := List.ofFn (binaryTranscript n.size n)

def readNat (bits : List Bool) : Nat := binaryValue bits.get

/-- Each gate starts with a three-bit tag. A wire index or fan-in is unary,
and the children of a gate follow in input order. -/
def encodeFormula {n : Nat} : UnboundedFormula (Fin n) → List Bool
  | .literal b => [false, false, b]
  | .input i => [false, true, false] ++ unary i.val
  | .neg p => [false, true, true] ++ encodeFormula p
  | @UnboundedFormula.all _ k children =>
      [true, false, false] ++ unary k ++ (List.finRange k).flatMap (fun i => encodeFormula (children i))
  | @UnboundedFormula.any _ k children =>
      [true, false, true] ++ unary k ++ (List.finRange k).flatMap (fun i => encodeFormula (children i))

mutual
  def readFormula (n : Nat) (fuel : Nat) (bits : List Bool) : Option (UnboundedFormula (Fin n) × List Bool) :=
    match fuel, bits with
    | 0, _ => none
    | _ + 1, false :: false :: b :: rest => some (.literal b, rest)
    | _ + 1, false :: true :: false :: rest => do
      let (val, suffix) ← readUnary rest
      if h : val < n then some (.input ⟨val, h⟩, suffix) else none
    | fuel + 1, false :: true :: true :: rest => do
      let (p, suffix) ← readFormula n fuel rest
      pure (.neg p, suffix)
    | fuel + 1, true :: false :: disjunction :: rest => do
      let (arity, rest) ← readUnary rest
      let (children, suffix) ← readArguments n fuel arity rest
      pure (if disjunction then .any children else .all children, suffix)
    | _ + 1, _ => none
  termination_by (fuel, 0)

  def readArguments (n : Nat) (fuel : Nat) (count : Nat) (bits : List Bool) :
      Option ((Fin count → UnboundedFormula (Fin n)) × List Bool) :=
    match count with
    | 0 => some (Fin.elim0, bits)
    | count + 1 => do
      let (p, rest) ← readFormula n fuel bits
      let (children, suffix) ← readArguments n fuel count rest
      pure (Fin.cons p children, suffix)
  termination_by (fuel, count + 1)
end

/-- Both sign tables and certificate rows use row-major order. -/
def encodeTable {rows columns : Nat} (bit : Fin rows → Fin columns → Bool) : List Bool :=
  List.ofFn fun slot : Fin (rows * columns) =>
    let (i, j) := finProdFinEquiv.symm slot
    bit i j

def readTable {rows columns : Nat} (bits : List Bool) (i : Fin rows) (j : Fin columns) : Bool :=
  let slot := finProdFinEquiv (i, j)
  bits.getD slot.val false

/-- Pad graph positions on or above the diagonal with zero. -/
def encodeSign {n : Nat} (sign : (i : Fin n) → Fin i.val → Bool) : List Bool :=
  encodeTable fun (i j : Fin n) => if h : j.val < i.val then sign i ⟨j.val, h⟩ else false

def readSign (n : Nat) (bits : List Bool) (i : Fin n) (j : Fin i.val) : Bool :=
  readTable bits i (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n)

def encodeSigns {n : Nat} (G : CertificateVerifier.Signs n) : List Bool :=
  encodeSign G.positive ++ encodeSign G.negative

def readSigns (n : Nat) (bits : List Bool) : CertificateVerifier.Signs n :=
  ⟨readSign n bits, readSign n (bits.drop (n * n))⟩

structure Instance where
  lastBit : Bool
  queries : Nat
  signs : CertificateVerifier.Signs queries
  formula : UnboundedFormula (Fin queries)
  threshold : Nat

def encodeInstance (I : Instance) : List Bool :=
  I.lastBit :: (unary I.queries ++ encodeSigns I.signs ++ encodeFormula I.formula ++ encodeNat I.threshold)

/-- Read the mode bit, vertex count and two sign tables, then one formula.
All remaining bits are the big-endian threshold. -/
def readInstance : List Bool → Option Instance
  | [] => none
  | lastBit :: rest => do
    let (n, rest) ← readUnary rest
    if 2 * (n * n) ≤ rest.length then
      let signs := readSigns n rest
      let afterSigns := rest.drop (2 * (n * n))
      let (formula, afterFormula) ← readFormula n afterSigns.length afterSigns
      pure ⟨lastBit, n, signs, formula, readNat afterFormula⟩
    else none

def Accepts (I : Instance) : Prop :=
  if I.lastBit then
    RankAtLeast (FinalOutput.graph I.signs.graph) FinalOutput.out
      (FinalOutput.actual (I.formula.eval ·)) I.threshold
  else RankAtLeast I.signs.graph (I.formula.eval ·) (topSystem I.queries) I.threshold

def Language (bits : List Bool) : Prop :=
  ∃ I, readInstance bits = some I ∧ Accepts I

end NPOracle.ThresholdEncoding
