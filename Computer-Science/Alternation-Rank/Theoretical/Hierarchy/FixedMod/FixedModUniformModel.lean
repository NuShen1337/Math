import Theoretical.Hierarchy.FixedMod.FixedModCountingModel
import Theoretical.Hierarchy.Field.PrimeModPrefixModel
import Theoretical.Hierarchy.Toda.TodaHierarchyModel
import Theoretical.Hierarchy.Advice.RawParityWitnessModel
import Theoretical.Hierarchy.Advice.RandomQueryModel
import Theoretical.Hierarchy.Toda.TodaBatchModel
import Theoretical.Machines.BitOracle.BitOracleCountModel
import Theoretical.Hierarchy.Advice.ShiftBatchModel
import Mathlib.Data.Nat.Log

namespace NPOracle.FixedModUniform

open Polynomial SATQueryCertificate BitOracleTime FixedModCounting BinaryResidue
  PrimeModReadout TodaExistential Quantifiers TodaExistential.Timed
  ParityIsolation AdaptiveSATBlocks

/-- Standard `Mod_{q₀} P` with the nonzero-mod-`q₀` acceptance convention. -/
def InModP (q₀ : Nat) (L : List Bool → Prop) : Prop :=
  ∃ (w : Polynomial Nat) (V : Generator), ∀ x : List Bool,
    L x ↔ eventCount (Transcript (w.eval x.length))
      (fun y => V.generate (frame x (List.ofFn y)) = [true]) % q₀ ≠ 0

/-- Number of accepting assignments of a Boolean circuit. -/
noncomputable def acceptingCount {n : Nat} (C : BooleanCircuit n) : Nat :=
  eventCount (Transcript n) (fun x => C.eval x = true)

/-- Exact accepting-witness residue of a raw encoded circuit word modulo `q₀`.
Invalid circuit encodings contribute `0`. -/
noncomputable def modCount (q₀ : Nat) (word : List Bool) : Nat :=
  rawParityWitnessCount word % q₀

/-- Canonical arity-aware `Mod_{q₀} P`-complete language on raw circuit words,
matching `BinaryResidue.encodeParityCircuit` / `readParityCircuit` and
`BitOracleCount.parityLanguage` when `q₀ = 2`. -/
def modLanguage (q₀ : Nat) (word : List Bool) : Prop :=
  modCount q₀ word ≠ 0

/-- Test whether every bit of a transcript is `false`. -/
def allFalse {m : Nat} (x : Transcript m) : Bool :=
  (List.ofFn fun i => !x i).all id

/-! ### Explicit `BooleanCircuit` scaling and shifting -/

def renameFormula {α β : Type} (f : α → β) : UnboundedFormula α → UnboundedFormula β
  | .literal b => .literal b
  | .input a => .input (f a)
  | .neg p => .neg (renameFormula f p)
  | .all args => .all (fun i => renameFormula f (args i))
  | .any args => .any (fun i => renameFormula f (args i))

def scaleWire (n b g : Nat) (w : Fin (n + g)) : Fin (n + b + g) :=
  if h : w.val < n then ⟨w.val, by omega⟩ else ⟨b + w.val, by omega⟩

/-- Multiply a circuit's accepting count by `k` (assuming `k ≤ 2 ^ b`) by
conjunction with `binaryValue pad < k` on `b` fresh pad inputs. -/
def scaleCircuit (k b : Nat) {n : Nat} (C : BooleanCircuit n) : BooleanCircuit (n + b) where
  gateCount := C.gateCount + 1
  gate i :=
    if h : i.val < C.gateCount then
      renameFormula (scaleWire n b i.val) (C.gate ⟨i.val, h⟩)
    else
      UnboundedFormula.both
        (.input ((scaleWire n b C.gateCount C.output).cast (by omega)))
        (UnboundedFormula.wordLt (fun j : Fin b => .input ⟨n + j.val, by omega⟩) k)
  output := Fin.last (n + b + C.gateCount)

def shiftWire (n b g : Nat) (w : Fin (n + g)) : Fin (1 + (n + b) + g) :=
  if h : w.val < n then ⟨1 + w.val, by omega⟩ else ⟨1 + b + w.val, by omega⟩

/-- Add `offset p r` accepting assignments to `C` (assuming `offset p r ≤ 2 ^ b`).
Input `0 = false` evaluates `C` on `x` with zero padding `pad`; input `0 = true`
accepts iff `x` is all zero and `binaryValue pad < offset p r`. -/
def shiftCircuit (p b : Nat) (r : Fin p) {n : Nat} (C : BooleanCircuit n) :
    BooleanCircuit (1 + (n + b)) where
  gateCount := C.gateCount + 1
  gate i :=
    if h : i.val < C.gateCount then
      renameFormula (shiftWire n b i.val) (C.gate ⟨i.val, h⟩)
    else
      let flag : UnboundedFormula (Fin (1 + (n + b) + i.val)) := .input ⟨0, by omega⟩
      let xZero : UnboundedFormula (Fin (1 + (n + b) + i.val)) :=
        .all (fun j : Fin n => .neg (.input ⟨1 + j.val, by omega⟩))
      let padZero : UnboundedFormula (Fin (1 + (n + b) + i.val)) :=
        .all (fun j : Fin b => .neg (.input ⟨1 + n + j.val, by omega⟩))
      let padLt : UnboundedFormula (Fin (1 + (n + b) + i.val)) :=
        UnboundedFormula.wordLt (fun j : Fin b => .input ⟨1 + n + j.val, by omega⟩) (offset p r)
      UnboundedFormula.select flag (.both xZero padLt)
        (.both (.input ((shiftWire n b C.gateCount C.output).cast (by omega))) padZero)
  output := Fin.last (1 + (n + b) + C.gateCount)

/-! ### Bit-level layouts for fixed-prime Toda–Ogiwara seeds and witnesses -/

def tagBits (p : Nat) : Nat := Nat.clog 2 p

def blockLen (p wLen : Nat) : Nat := 1 + (tagBits p + (p - 1) * wLen)

def flatLen (p slots wLen : Nat) : Nat := slots + slots * blockLen p wLen

def existsWitLen (p n wLen : Nat) : Nat :=
  flatLen p 2 (flatLen p (Slots n) (n + flatLen p (2 * rounds n) wLen))

def witLen (p : Nat) : Quantifiers → Nat
  | .done => 0
  | .existsBits n rest => existsWitLen p n (witLen p rest)
  | .forallBits n rest => flatLen p 1 (existsWitLen p n (flatLen p 1 (witLen p rest)))

noncomputable def flatPoly (p : Nat) (slots w : Polynomial Nat) : Polynomial Nat :=
  slots + slots * (C 1 + (C (tagBits p) + C (p - 1) * w))

noncomputable def existsWitPoly (p : Nat) (n w : Polynomial Nat) : Polynomial Nat :=
  flatPoly p (C 2) (flatPoly p (C 9 * (n + C 3)) (n + flatPoly p (C 16 * (n + C 4)) w))

noncomputable def witPoly (p : Nat) : Blocks → Polynomial Nat
  | .done => 0
  | .existsBits n rest => existsWitPoly p n (witPoly p rest)
  | .forallBits n rest => flatPoly p (C 1) (existsWitPoly p n (flatPoly p (C 1) (witPoly p rest)))

def batchTapeLen (n : Nat) : Nat := 9 * ((n + 3) * ((n + 3) * (n + 1)))

def doubleTapeLen (n : Nat) : Nat := batchTapeLen n + batchTapeLen n

def coinLen : Quantifiers → Nat
  | .done => 0
  | .existsBits n rest => 2 * rounds n * coinLen rest + doubleTapeLen n
  | .forallBits n rest => 2 * rounds n * coinLen rest + doubleTapeLen n

noncomputable def doubleTapePoly (n : Polynomial Nat) : Polynomial Nat :=
  C 9 * ((n + C 3) * ((n + C 3) * (n + C 1))) + C 9 * ((n + C 3) * ((n + C 3) * (n + C 1)))

noncomputable def coinPoly : Blocks → Polynomial Nat
  | .done => 0
  | .existsBits n rest => C 16 * (n + C 4) * coinPoly rest + doubleTapePoly n
  | .forallBits n rest => C 16 * (n + C 4) * coinPoly rest + doubleTapePoly n

def decodeRow {n : Nat} (bits : Transcript (n + 1)) : ParityIsolation.Row n :=
  let (vec, off) := readPair (m := n) (n := 1) bits
  (fun i => fieldBit (vec i), fieldBit (off 0))

def decodeBatchTape {n : Nat} (bits : Transcript (batchTapeLen n)) : BatchTape n :=
  fun copy k row =>
    let byCopy := readTable (m := 9) (n := (n + 3) * ((n + 3) * (n + 1))) bits copy
    let byK := readTable (m := n + 3) (n := (n + 3) * (n + 1)) byCopy k
    decodeRow (readTable (m := n + 3) (n := n + 1) byK ⟨row.val, row.isLt.trans k.isLt⟩)

def decodeDoubleTape {n : Nat} (bits : Transcript (doubleTapeLen n)) : DoubleTape n :=
  let (t1, t2) := readPair (m := batchTapeLen n) (n := batchTapeLen n) bits
  (decodeBatchTape t1, decodeBatchTape t2)

def decodeCoin : (qs : Quantifiers) → Transcript (coinLen qs) → Seed qs
  | .done, _ => ()
  | .existsBits n rest, bits =>
    let (amp, dbl) := readPair (m := 2 * rounds n * coinLen rest) (n := doubleTapeLen n) bits
    (fun i => decodeCoin rest (readTable amp i), decodeDoubleTape dbl)
  | .forallBits n rest, bits =>
    let (amp, dbl) := readPair (m := 2 * rounds n * coinLen rest) (n := doubleTapeLen n) bits
    (fun i => decodeCoin rest (readTable amp i), decodeDoubleTape dbl)

def flatAssign : (qs : Quantifiers) → Assignments qs → List Bool
  | .done, _ => []
  | .existsBits _ rest, (x, ys) => List.ofFn x ++ flatAssign rest ys
  | .forallBits _ rest, (x, ys) => List.ofFn x ++ flatAssign rest ys

/-- Direct bit-level verifier for a `Block p W` layout (rejecting invalid
padding/tags so the accepting-transcript count equals the exact `Block p W`
accepting-witness count). -/
def evalBlock (p wLen : Nat) (verify : Transcript wLen → Bool) (guess : Bool)
    (bits : Transcript (blockLen p wLen)) : Bool :=
  let (tagBit, rest) := readPair (m := 1) (n := tagBits p + (p - 1) * wLen) bits
  if tagBit 0 then
    let (tagBs, copiesBs) := readPair (m := tagBits p) (n := (p - 1) * wLen) rest
    let tag := binaryValue tagBs
    decide (tag < p - 1) && (!guess || decide (tag = 0)) &&
      (List.ofFn fun j : Fin (p - 1) => verify (readTable copiesBs j)).all id
  else
    allFalse rest && !guess

def evalFlat (p slots wLen : Nat) (verify : Fin slots → Transcript wLen → Bool)
    (out : Transcript slots → Bool) (bits : Transcript (flatLen p slots wLen)) : Bool :=
  let (guesses, blocks) := readPair (m := slots) (n := slots * blockLen p wLen) bits
  out guesses &&
    (List.ofFn fun i : Fin slots => evalBlock p wLen (verify i) (guesses i) (readTable blocks i)).all id

def evalNegate (p wLen : Nat) (verify : Transcript wLen → Bool) :
    Transcript (flatLen p 1 wLen) → Bool :=
  evalFlat p 1 wLen (fun _ => verify) (fun r => !r 0)

def evalAmplify (p n sLen wLen : Nat)
    (verify : Transcript sLen → Transcript n → Transcript wLen → Bool)
    (tapes : Transcript (2 * rounds n * sLen)) (x : Transcript n) :
    Transcript (flatLen p (2 * rounds n) wLen) → Bool :=
  evalFlat p (2 * rounds n) wLen (fun j => verify (readTable tapes j) x) majority

def evalTensor (n wLen : Nat) (verify : Transcript n → Transcript wLen → Bool)
    (tape : Transcript (batchTapeLen n)) (i : Fin (Slots n))
    (bits : Transcript (n + wLen)) : Bool :=
  let (copy, k) := (finProdFinEquiv (m := 9) (n := n + 3)).symm i
  let (x, w) := readPair (m := n) (n := wLen) bits
  if hashValue (decodeBatchTape tape copy k) (assignmentVector x) = 0 then
    verify x w
  else false

def evalExistsStep (p n sLen wLen : Nat)
    (verify : Transcript sLen → Transcript n → Transcript wLen → Bool)
    (coins : Transcript (2 * rounds n * sLen + doubleTapeLen n)) :
    Transcript (existsWitLen p n wLen) → Bool :=
  let (amp, dbl) := readPair (m := 2 * rounds n * sLen) (n := doubleTapeLen n) coins
  let (t1, t2) := readPair (m := batchTapeLen n) (n := batchTapeLen n) dbl
  evalFlat p 2 _ (fun j =>
    let bt := if j.val = 0 then t1 else t2
    evalFlat p (Slots n) (n + flatLen p (2 * rounds n) wLen)
      (evalTensor n _ (evalAmplify p n sLen wLen verify amp) bt)
      (fun ans => (List.ofFn ans).any id))
    (fun r => r 0 || r 1)

def evalPrefix (p : Nat) : (qs : Quantifiers) → (List Bool → Bool) →
    Transcript (coinLen qs) → Transcript (witLen p qs) → Bool
  | .done, body, _, _ => body []
  | .existsBits n rest, body, coins, wit =>
    evalExistsStep p n (coinLen rest) (witLen p rest)
      (fun s x w => evalPrefix p rest (fun tail => body (List.ofFn x ++ tail)) s w) coins wit
  | .forallBits n rest, body, coins, wit =>
    evalNegate p _ (evalExistsStep p n (coinLen rest) (flatLen p 1 (witLen p rest))
      (fun s x w => evalNegate p (witLen p rest)
        (evalPrefix p rest (fun tail => body (List.ofFn x ++ tail)) s) w) coins) wit

end NPOracle.FixedModUniform
