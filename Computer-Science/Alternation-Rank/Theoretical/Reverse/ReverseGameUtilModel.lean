import Theoretical.Rank.ActualRankEncodingModel
import Theoretical.Machines.SAT.SATQueryCertificateModel
import Theoretical.Machines.BitOracle.BitEmitModel
import Theoretical.Machines.Circuits.RawCircuitTMModel
import Theoretical.Machines.BitOracle.BitMachineCleanModel

namespace NPOracle.ReverseGame

open ThresholdEncoding SATQueryCertificate

/-! ### Formula & circuit builder utilities -/

/-- Rename input wires of an `UnboundedFormula`. -/
def remapFormula {α β : Type} (f : α → β) : UnboundedFormula α → UnboundedFormula β
  | .literal b => .literal b
  | .input a => .input (f a)
  | .neg p => .neg (remapFormula f p)
  | .all args => .all (fun i => remapFormula f (args i))
  | .any args => .any (fun i => remapFormula f (args i))

def formulaImplies {α : Type} (p q : UnboundedFormula α) : UnboundedFormula α :=
  .either (.neg p) q

/-- Big-endian strict inequality `a < b` between two `n`-bit wire vectors. -/
def formulaWordLt {α : Type} {n : Nat} (a b : Fin n → UnboundedFormula α) : UnboundedFormula α :=
  .any fun i : Fin n =>
    .both (.both (.neg (a i)) (b i))
      (.all fun j : Fin n => if j < i then .agree (a j) (b j) else .literal true)

/-- Pointwise equality `a = b` between two `n`-bit wire vectors. -/
def formulaWordEq {α : Type} {n : Nat} (a b : Fin n → UnboundedFormula α) : UnboundedFormula α :=
  .all fun i : Fin n => .agree (a i) (b i)

/-- A topologically ordered circuit body without a designated output wire.
Allows `n = 0` with `gateCount = 0`. -/
structure CircuitBody (n : Nat) where
  gateCount : Nat
  gate : (i : Fin gateCount) → UnboundedFormula (Fin (n + i.val))

namespace CircuitBody

variable {n : Nat}

def empty (n : Nat) : CircuitBody n :=
  ⟨0, fun i => i.elim0⟩

def formulaNodes (B : CircuitBody n) : Nat :=
  ((List.finRange B.gateCount).map fun i => (B.gate i).size).sum

def values (B : CircuitBody n) (x : Transcript n) : (k : Nat) → k ≤ B.gateCount → Transcript (n + k)
  | 0, _ => x
  | k + 1, h => Fin.snoc (B.values x k (Nat.le_of_succ_le h))
      ((B.gate ⟨k, h⟩).eval (B.values x k (Nat.le_of_succ_le h)))

def evalAll (B : CircuitBody n) (x : Transcript n) : Transcript (n + B.gateCount) :=
  B.values x B.gateCount (Nat.le_refl _)

def finish (B : CircuitBody n) (out : Fin (n + B.gateCount)) : BooleanCircuit n :=
  ⟨B.gateCount, B.gate, out⟩

/-- Append a single gate reading the current wires `0 .. n + B.gateCount - 1`. -/
def push (B : CircuitBody n) (p : UnboundedFormula (Fin (n + B.gateCount))) : CircuitBody n where
  gateCount := B.gateCount + 1
  gate i :=
    if h : i.val < B.gateCount then
      B.gate ⟨i.val, h⟩
    else
      remapFormula (Fin.cast (by omega)) p

def lastWire (B : CircuitBody n) (p : UnboundedFormula (Fin (n + B.gateCount))) :
    Fin (n + (B.push p).gateCount) :=
  Fin.last (n + B.gateCount)

/-- Wire map placing a subcircuit of arity `m` starting at gate offset `shift = n + B.gateCount`. -/
def embedWire {m shift k : Nat} (arg : Fin m → Fin shift) (w : Fin (m + k)) : Fin (shift + k) :=
  if h : w.val < m then
    (arg ⟨w.val, h⟩).castAdd k
  else
    ⟨shift + (w.val - m), by omega⟩

/-- Embed a `BooleanCircuit m` into `B`, connecting its inputs through `arg`.
Zero blowup: `gateCount` and `formulaNodes` add directly. -/
def embed (B : CircuitBody n) {m : Nat} (sub : BooleanCircuit m)
    (arg : Fin m → Fin (n + B.gateCount)) : CircuitBody n where
  gateCount := B.gateCount + sub.gateCount
  gate i :=
    if h : i.val < B.gateCount then
      B.gate ⟨i.val, h⟩
    else
      let j : Fin sub.gateCount := ⟨i.val - B.gateCount, by omega⟩
      have he : n + B.gateCount + j.val = n + i.val := by dsimp [j]; omega
      remapFormula (fun w => Fin.cast he (embedWire arg w)) (sub.gate j)

def embedOut (B : CircuitBody n) {m : Nat} (sub : BooleanCircuit m)
    (arg : Fin m → Fin (n + B.gateCount)) : Fin (n + (B.embed sub arg).gateCount) :=
  Fin.cast (Nat.add_assoc n B.gateCount sub.gateCount) (embedWire arg sub.output)

/-- Prefix sum of `f 0 + ... + f (r - 1)`. -/
def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => prefixSum f r + f r

/-- Iteratively embed `sub 0, ..., sub (k - 1)` into `B`, storing the exact gate-count offset. -/
def embedFamilyAux (B : CircuitBody n) : {k : Nat} → {m : Fin k → Nat} →
    (sub : (i : Fin k) → BooleanCircuit (m i)) →
    ((i : Fin k) → Fin (m i) → Fin (n + B.gateCount)) →
    { C : CircuitBody n //
      C.gateCount = B.gateCount + prefixSum (fun r => if h : r < k then (sub ⟨r, h⟩).gateCount else 0) k }
  | 0, _, _, _ => ⟨B, rfl⟩
  | k + 1, _, sub, arg =>
    let prev := B.embedFamilyAux (fun i : Fin k => sub i.castSucc) (fun i => arg i.castSucc)
    have hle : n + B.gateCount ≤ n + prev.val.gateCount := by rw [prev.property]; omega
    let next := prev.val.embed (sub (Fin.last k)) (fun w => (arg (Fin.last k) w).castLE hle)
    ⟨next, by
      have hpre : ∀ (r : Nat), r ≤ k →
          prefixSum (fun t => if h : t < k then (sub ⟨t, Nat.lt_succ_of_lt h⟩).gateCount else 0) r =
          prefixSum (fun t => if h : t < k + 1 then (sub ⟨t, h⟩).gateCount else 0) r := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r ih =>
          intro hr
          have h1 : r < k := hr
          have h2 : r < k + 1 := Nat.lt_succ_of_lt hr
          simp only [prefixSum, h1, h2, dite_true]
          rw [ih (Nat.le_of_succ_le hr)]
      change prev.val.gateCount + (sub (Fin.last k)).gateCount = _
      rw [prev.property, prefixSum, Nat.add_assoc]
      simp only [Fin.castSucc_mk, Fin.last, Nat.lt_succ_self, dite_true, hpre k (Nat.le_refl k)]⟩

def embedFamily (B : CircuitBody n) {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i))
    (arg : (i : Fin k) → Fin (m i) → Fin (n + B.gateCount)) : CircuitBody n :=
  (B.embedFamilyAux sub arg).val

def embedFamilyOffset (B : CircuitBody n) {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i)) (r : Nat) : Nat :=
  n + B.gateCount + prefixSum (fun t => if h : t < k then (sub ⟨t, h⟩).gateCount else 0) r

private theorem prefixSum_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    prefixSum f a ≤ prefixSum f b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact (ih hab).trans (Nat.le_add_right _ _)
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

def embedFamilyOut (B : CircuitBody n) {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i))
    (arg : (i : Fin k) → Fin (m i) → Fin (n + B.gateCount)) (i : Fin k) :
    Fin (n + (B.embedFamily sub arg).gateCount) :=
  let w := (sub i).output
  if h : w.val < m i then
    ⟨(arg i ⟨w.val, h⟩).val, by
      have ha := (arg i ⟨w.val, h⟩).isLt
      have hg := (B.embedFamilyAux sub arg).property
      change _ < n + (B.embedFamilyAux sub arg).val.gateCount
      omega⟩
  else
    ⟨B.embedFamilyOffset sub i.val + (w.val - m i), by
      have hw := w.isLt
      have hg := (B.embedFamilyAux sub arg).property
      have hm := prefixSum_mono (fun t => if h : t < k then (sub ⟨t, h⟩).gateCount else 0) (show i.val + 1 ≤ k from i.isLt)
      have hsucc : prefixSum (fun t => if h : t < k then (sub ⟨t, h⟩).gateCount else 0) (i.val + 1) =
          prefixSum (fun t => if h : t < k then (sub ⟨t, h⟩).gateCount else 0) i.val + (sub i).gateCount := by
        simp [prefixSum, i.isLt]
      change _ < n + (B.embedFamilyAux sub arg).val.gateCount
      unfold embedFamilyOffset
      omega⟩

end CircuitBody

/-- Total size metric for a `BooleanCircuit`: gate count plus formula nodes. -/
def circuitSize {n : Nat} (C : BooleanCircuit n) : Nat :=
  C.gateCount + C.formulaNodes

/-! ### Self-delimiting frame helpers & canonical bit trimming -/

/-- Parse `SATQueryCertificate.frame a b = unary a.length ++ a ++ b`. -/
def readFrame (bits : List Bool) : Option (List Bool × List Bool) := do
  let (len, rest) ← readUnary bits
  if len ≤ rest.length then
    some (rest.take len, rest.drop len)
  else none

/-- Parse `k` concatenated framed words (inverse of `BitEmit.table`). -/
def readFrameList : Nat → List Bool → Option (List (List Bool) × List Bool)
  | 0, bits => some ([], bits)
  | k + 1, bits => do
    let (hd, rest) ← readFrame bits
    let (tl, suffix) ← readFrameList k rest
    some (hd :: tl, suffix)

/-- Stream transducer stripping all leading `false` bits. -/
def stripLeadingFalseTable : BitStream.Table :=
  ⟨Bool, inferInstance, false,
    fun seen b =>
      if seen then (true, some b)
      else if b then (true, some true)
      else (false, none),
    fun _ => none⟩

/-- Strip leading `false` bits (converts any fixed-width big-endian `n` into `encodeNat n`). -/
def stripLeadingFalse (bits : List Bool) : List Bool :=
  stripLeadingFalseTable.apply false bits

/-- Fixed-width big-endian binary encoding of `n` in `width` bits. -/
def bigEndian (width n : Nat) : List Bool :=
  List.ofFn (binaryTranscript width n)

/-- Right-shift `bits` (big-endian) by `k` bits, dropping the `k` least significant bits. -/
def shiftRightBits (bits : List Bool) (k : Nat) : List Bool :=
  bits.take (bits.length - k)

/-- Extract the `j`-th least significant bit (0-indexed) of a big-endian bit string. -/
def testBitBigEndian (bits : List Bool) (j : Nat) : Bool :=
  if j < bits.length then bits[bits.length - 1 - j]?.getD false else false

/-! ### Streaming validator & wire-remapper for `ActualRankEncoding.encodeCircuit` -/

/-- One token step scanning a preorder stream of `ActualRankEncoding.encodeCircuit` gates.
State is `(ok, doneGates, pending, rem)`. When `ok = true`, we finish cleanly once
`doneGates = count` and `pending = 0`. -/
structure ParseState where
  ok : Bool
  done : Nat
  pending : Nat
  rem : List Bool

def parseStep (arity count : Nat) (st : ParseState) : ParseState :=
  if !st.ok then st
  else if st.pending = 0 then
    if st.done < count then ⟨true, st.done + 1, 1, st.rem⟩
    else st
  else
    let p := st.pending - 1
    let maxW := arity + (st.done - 1)
    match st.rem with
    | false :: false :: _ :: rest => ⟨true, st.done, p, rest⟩
    | false :: true :: false :: rest =>
      match readUnary rest with
      | some (v, tail) => if v < maxW then ⟨true, st.done, p, tail⟩ else ⟨false, 0, 0, []⟩
      | none => ⟨false, 0, 0, []⟩
    | false :: true :: true :: rest => ⟨true, st.done, p + 1, rest⟩
    | true :: false :: _ :: rest =>
      match readUnary rest with
      | some (k, tail) => ⟨true, st.done, p + k, tail⟩
      | none => ⟨false, 0, 0, []⟩
    | _ => ⟨false, 0, 0, []⟩

/-- Encode `ParseState` into a bit string for `BitEmit.Writes.iterate`. -/
def encodeParseState (st : ParseState) : List Bool :=
  st.ok :: (unary st.done ++ unary st.pending ++ st.rem)

/-- Validate and split `ActualRankEncoding.readCircuit arity bits`, returning the remaining
suffix length if valid. -/
def splitCircuitRaw (arity : Nat) (bits : List Bool) : Option (List Bool × List Bool) :=
  match ActualRankEncoding.readCircuit arity bits with
  | some (C, suffix) => some (ActualRankEncoding.encodeCircuit C, suffix)
  | none => none

/-- Extract the header `(gateCount, output, gateStream)` of an encoded circuit. -/
def splitCircuitFields (bits : List Bool) : Option (Nat × Nat × List Bool) := do
  let (g, r1) ← readUnary bits
  let (o, r2) ← readUnary r1
  some (g, o, r2)

/-- Remap a single formula token stream using `f : Nat → Nat` on every `.input w` token.
State is `(rem, out)`. -/
def remapStep (f : Nat → Nat) (rem out : List Bool) : List Bool × List Bool :=
  match rem with
  | [] => ([], out)
  | false :: false :: b :: rest => (rest, out ++ [false, false, b])
  | false :: true :: false :: rest =>
    match readUnary rest with
    | some (v, tail) => (tail, out ++ [false, true, false] ++ unary (f v))
    | none => ([], out)
  | false :: true :: true :: rest => (rest, out ++ [false, true, true])
  | true :: false :: b :: rest =>
    match readUnary rest with
    | some (k, tail) => (tail, out ++ [true, false, b] ++ unary k)
    | none => ([], out)
  | _ => ([], out)

def remapStreamAux (f : Nat → Nat) : Nat → List Bool × List Bool → List Bool × List Bool
  | 0, p => p
  | k + 1, p => remapStreamAux f k (remapStep f p.1 p.2)

def remapStream (f : Nat → Nat) (bits : List Bool) : List Bool :=
  (remapStreamAux f bits.length (bits, [])).2

/-- Cleaned `RawCircuitTM.machine` returning `[C.eval x]` on `RawCircuitTM.input x (encodeCircuit C)`. -/
noncomputable def rawCircuitCleanMachine : Turing.FinTM2 :=
  BitMachineClean.machine RawCircuitTM.machine (BitMachineClean.workSlots RawCircuitTM.machine)

/-- Total polynomial clock for `RawCircuitTM.machine`. -/
def rawCircuitClock (n : Nat) : Nat := 32 * (n + 1) ^ 2

end NPOracle.ReverseGame
