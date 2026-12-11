import Theoretical.WeakList.WeakListAlgebraModel
import Theoretical.WeakList.WeakListCurveModel
import Theoretical.Hierarchy.Field.BinaryResidueEncodingModel
import Theoretical.Hierarchy.Field.ResidueUniformModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Machines.BitOracle.BitWriterModel

namespace NPOracle.WeakList

open BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit AdaptiveSATBlocks

/-- One repeated-squaring step computing `a^(2^h - 2) = ∏_{k = 1}^{h - 1} a^(2^k)`
without iterating over `2^h`. State is `(acc, sq)` where after `step` iterations
`sq = a^(2^(step + 1))` and `acc = ∏_{k = 1}^{step} a^(2^k)`. -/
def fastInvStep {h : Nat} (modulus : Coefficients h)
    (st : Coefficients h × Coefficients h) : Coefficients h × Coefficients h :=
  let nextSq := BinaryResidue.multiply modulus st.2 st.2
  (BinaryResidue.multiply modulus st.1 st.2, nextSq)

/-- Iterate `fastInvStep` `k` times. -/
def fastInvIter {h : Nat} (modulus : Coefficients h)
    (init : Coefficients h × Coefficients h) : Nat → Coefficients h × Coefficients h
  | 0 => init
  | k + 1 => fastInvStep modulus (fastInvIter modulus init k)

/-- Polynomial-time multiplicative inverse in `𝔽_{2^h}` via Fermat's little theorem
`a ↦ a^(2^h - 2)` (maps `0 ↦ 0` and takes only `h - 1` squaring/multiply steps). -/
def fastInv {h : Nat} (modulus a : Coefficients h) : Coefficients h :=
  if decide (coeffs a = List.replicate h false) then fun _ => 0
  else
    let a2 := BinaryResidue.multiply modulus a a
    (fastInvIter modulus (oneCoeffs h, a2) (h - 1)).1

/-- `RingOps` instance on fixed-width `h`-bit vectors representing `𝔽_{2^h}`. -/
def RingOps.ofBinary (h : Nat) (modulus : Coefficients h) : RingOps (Coefficients h) where
  zero := fun _ => 0
  one := oneCoeffs h
  add := BinaryResidue.add
  sub := BinaryResidue.add
  mul := BinaryResidue.multiply modulus
  inv := fastInv modulus
  eq a b := decide (coeffs a = coeffs b)

/-- Distinct binary field element indexed by `j` via little-endian bits of `j`
(specifically `entry h j` is injective for `j < 2^h`, or even simpler: `lowEntry h j`
writes `decide ((j / 2^i) % 2 = 1)` at bit `i`, directly computable in `h` steps!). -/
def lowEntry (h j : Nat) : Coefficients h :=
  (vectorCode h).symm fun i : Fin h => decide (j.testBit i.val)

/-- Abscissa `pts j = lowEntry h (j + 1)` — distinct and nonzero whenever `J + 1 ≤ 2^h`. -/
def binAbscissas (h J : Nat) : Fin J → Coefficients h :=
  fun j => lowEntry h (j.val + 1)

/-- Convert a fixed-length transcript to a binary field element. -/
def transcriptToCoeff (h : Nat) (t : Transcript h) : Coefficients h :=
  (vectorCode h).symm t

/-- Convert a binary field element to a fixed-length transcript. -/
def coeffToTranscript (h : Nat) (c : Coefficients h) : Transcript h :=
  vectorCode h c

/-- Encode an optional fixed-width word `Option (List Bool)` of width `w` as `w + 1` bits:
`false :: replicate w false` for `none`, `true :: bits` for `some bits`. -/
def encOpt (w : Nat) (o : Option (List Bool)) : List Bool :=
  match o with
  | none => false :: List.replicate w false
  | some bits => true :: bits

/-- Encode a fixed-length vector of fixed-width words by concatenation. -/
def encVec {n : Nat} (f : Fin n → List Bool) : List Bool :=
  (List.ofFn f).flatten

/-- Encode a field element. -/
def encField {h : Nat} (x : Coefficients h) : List Bool :=
  coeffs x

/-- Encode a vector of field elements (e.g. a point in `𝔽_{2^h}^s` or a polynomial). -/
def encFieldVec {h n : Nat} (v : Fin n → Coefficients h) : List Bool :=
  encVec fun i => encField (v i)

/-- Encode a matrix of field elements row-major (`m × n × h` bits). -/
def encFieldMat {h m n : Nat} (A : Fin m → Fin n → Coefficients h) : List Bool :=
  encVec fun i => encFieldVec (A i)

/-- Encode a `SudanNode` (`(D + 1 + K * L) * h` bits). -/
def encSudanNode {h D K L : Nat} (nd : SudanNode (Coefficients h) D K L) : List Bool :=
  encFieldVec nd.1 ++ encFieldMat nd.2

/-- Encode a `Fin n → Option β` array of width-`w` optional items (`n * (w + 1)` bits). -/
def encOptVec {β : Type} {n : Nat} (w : Nat) (enc : β → List Bool) (xs : Fin n → Option β) : List Bool :=
  encVec fun i => encOpt w ((xs i).map enc)

/-- Unpack a fixed-width array of `n` field elements from a `Transcript (n * h)` using `readTable`. -/
def transcriptToFieldVec (s h : Nat) (t : Transcript (s * h)) : Fin s → Coefficients h :=
  fun i => transcriptToCoeff h (readTable t i)

/-- Unpack a fixed-width `n`-entry optional field-element list from a flat bit word of width `n * (h + 1)`. -/
def transcriptToOptFieldVec (B h : Nat) (t : Transcript (B * (h + 1))) : Fin B → Option (Coefficients h) :=
  fun b =>
    let row := readTable t b
    let (flag, body) := readPair (m := 1) (n := h) (fun i => row ⟨i.val, by have := i.isLt; omega⟩)
    if flag ⟨0, Nat.zero_lt_one⟩ then some (transcriptToCoeff h body) else none

/-- Encode `Option (Coefficients h)` as a `Transcript (h + 1)`. -/
def optCoeffToWord (h : Nat) (o : Option (Coefficients h)) : List Bool :=
  encOpt h (o.map encField)

/-- First `some v` appearing strictly more than `n / 2` times in `xs : Fin n → Option α`, or `none`. -/
def majorityOpt {α : Type} (eq : α → α → Bool) {n : Nat} (xs : Fin n → Option α) : Option α :=
  let idx := findFirst fun i : Fin n =>
    match xs i with
    | none => false
    | some v =>
      let cnt := (List.ofFn fun j : Fin n =>
        match xs j with
        | none => false
        | some u => eq u v).count true
      decide (n < 2 * cnt)
  if hi : idx < n then xs ⟨idx, hi⟩ else none

/-- Combine a fixed-length vector of optional field-element lists across `J` slots. -/
def encOptFieldMat {h J B : Nat} (lists : Fin J → Fin B → Option (Coefficients h)) : List Bool :=
  encVec fun j => encOptVec h encField (lists j)

end NPOracle.WeakList
