import Theoretical.Compiler.CompilerTagCircuitResources

set_option backward.isDefEq.respectTransparency false

/-!
# NAND inversion at the original public-tape offsets

The input here is exactly the compiler's complete public tape. Tag wires are
selected using `tagWordOffset`; an already present sign bit is an unrestricted
constant-generation seed. No tag-only re-encoding, pinned-input hypothesis,
extra random bit, or reversed permutation convention is introduced.
-/
namespace NuSeal.CompilerTagCircuit
open Compiler NandArithmetic Turing Computability

/-- Select the original tag field, without adding gates or parsing an oracle. -/
def tapeTagSlots (a b rows columns wordWidth tagWidth : Nat)
    (j : Fin columns) (bit : Fin tagWidth) :
    Fin (publicTapeLength a b rows columns wordWidth tagWidth) :=
  ⟨tagWordOffset a b rows wordWidth tagWidth j.val + bit.val,
    tagWordOffset_in_tape a b rows columns wordWidth tagWidth j.val bit.val j.isLt bit.isLt⟩

/-- An actual sign-bit input is always present for each actual column, even
when the tag width is zero. Its Boolean value is not constrained. -/
def tapeSeed (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns) :
    Fin (publicTapeLength a b rows columns wordWidth tagWidth) :=
  ⟨signBitOffset a b rows columns wordWidth tagWidth i.val,
    signBitOffset_in_tape a b rows columns wordWidth tagWidth i.val i.isLt⟩

theorem tapeTagSlots_value (a b rows columns wordWidth tagWidth : Nat)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool)
    (j : Fin columns) :
    wordValue (x ∘ tapeTagSlots a b rows columns wordWidth tagWidth j) =
      readWord (List.ofFn x) (tagWordOffset a b rows wordWidth tagWidth j.val) tagWidth := by
  have he : (x ∘ tapeTagSlots a b rows columns wordWidth tagWidth j) =
      (fun bit : Fin tagWidth =>
        (List.ofFn x)[tagWordOffset a b rows wordWidth tagWidth j.val + bit.val]?.getD false) := by
    funext bit
    simp only [List.getElem?_ofFn, dite_eq_left (tagWordOffset_in_tape a b rows columns
      wordWidth tagWidth j.val bit.val j.isLt bit.isLt), Option.getD_some]
    rfl
  rw [he, wordValue_readWord]

/-- Exact equality to the original selection-sort permutation on the raw tape. -/
theorem tapeTagSlots_permutation (a b rows columns wordWidth tagWidth : Nat)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    tagPermutation (fun j => wordValue (x ∘ tapeTagSlots a b rows columns wordWidth tagWidth j)) =
      tapePermutation (List.ofFn x) a b rows columns wordWidth tagWidth := by
  unfold tapePermutation
  congr 1
  funext j
  exact tapeTagSlots_value a b rows columns wordWidth tagWidth x j

/-- One original column's inverse position, on the full original raw tape. -/
def tapeRankCircuit (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns) :
    Circuit (publicTapeLength a b rows columns wordWidth tagWidth) columns :=
  rankCircuit (tapeSeed a b rows columns wordWidth tagWidth i)
    (tapeTagSlots a b rows columns wordWidth tagWidth) i

/-- All columns' inverse positions, in `columns`-bit little-endian words. -/
def tapeRanksCircuit (a b rows columns wordWidth tagWidth : Nat) :
    Circuit (publicTapeLength a b rows columns wordWidth tagWidth) (columns * columns) :=
  ranksCircuit (tapeSeed a b rows columns wordWidth tagWidth)
    (tapeTagSlots a b rows columns wordWidth tagWidth)

def tapeInverseBits (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) : Fin columns → Bool :=
  KEStatementEncoding.encodeNat columns
    ((tapePermutation (List.ofFn x) a b rows columns wordWidth tagWidth).symm i).val

def tapeAllInverseBits (a b rows columns wordWidth tagWidth : Nat)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    Fin (columns * columns) → Bool :=
  fun p => tapeInverseBits a b rows columns wordWidth tagWidth (finProdFinEquiv.symm p).1 x
    (finProdFinEquiv.symm p).2

theorem tapeRankCircuit_inverse (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    wordValue ((tapeRankCircuit a b rows columns wordWidth tagWidth i).eval x) =
      ((tapePermutation (List.ofFn x) a b rows columns wordWidth tagWidth).symm i).val := by
  rw [tapeRankCircuit, rankCircuit_inverse, tapeTagSlots_permutation]

theorem tapeRankCircuit_eval (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    (tapeRankCircuit a b rows columns wordWidth tagWidth i).eval x =
      tapeInverseBits a b rows columns wordWidth tagWidth i x := by
  rw [← KEStatementEncoding.encodeNat_decodeNat
    ((tapeRankCircuit a b rows columns wordWidth tagWidth i).eval x),
    KEStatementEncoding.decodeNat_eq_wordValue, tapeRankCircuit_inverse]
  rfl

theorem tapeRanksCircuit_eval (a b rows columns wordWidth tagWidth : Nat)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    (tapeRanksCircuit a b rows columns wordWidth tagWidth).eval x =
      tapeAllInverseBits a b rows columns wordWidth tagWidth x := by
  rw [tapeRanksCircuit, ranksCircuit_eval]
  unfold allInverseBits inverseBits tapeAllInverseBits tapeInverseBits
  rw [tapeTagSlots_permutation]

/-- The block indexed by original column `i` is the sorted position that
`π` maps back to `i`, exactly the direction required for unpermuting. -/
theorem tapeRanksCircuit_word (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    wordValue (fun bit : Fin columns =>
      (tapeRanksCircuit a b rows columns wordWidth tagWidth).eval x (finProdFinEquiv (i, bit))) =
        ((tapePermutation (List.ofFn x) a b rows columns wordWidth tagWidth).symm i).val := by
  rw [tapeRanksCircuit, ranksCircuit_word, tapeTagSlots_permutation]

/-- The computed inverse rank is a genuine finite position, with no reduction
modulo `columns` or power-of-two truncation. -/
theorem tapeRankCircuit_value_lt (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    wordValue ((tapeRankCircuit a b rows columns wordWidth tagWidth i).eval x) < columns := by
  rw [tapeRankCircuit_inverse]
  exact ((tapePermutation (List.ofFn x) a b rows columns wordWidth tagWidth).symm i).isLt

/-- Converting the output word back to a bounded position and applying the
original sorted-to-original permutation returns exactly the original column. -/
theorem tapeRankCircuit_apply_inverse (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    tapePermutation (List.ofFn x) a b rows columns wordWidth tagWidth
      ⟨wordValue ((tapeRankCircuit a b rows columns wordWidth tagWidth i).eval x),
        tapeRankCircuit_value_lt a b rows columns wordWidth tagWidth i x⟩ = i := by
  have he : (⟨wordValue ((tapeRankCircuit a b rows columns wordWidth tagWidth i).eval x),
      tapeRankCircuit_value_lt a b rows columns wordWidth tagWidth i x⟩ : Fin columns) =
        (tapePermutation (List.ofFn x) a b rows columns wordWidth tagWidth).symm i := by
    apply Fin.ext
    exact tapeRankCircuit_inverse a b rows columns wordWidth tagWidth i x
  rw [he, Equiv.apply_symm_apply]

/-- One inverse-word machine receives the full original tape as ordinary bits. -/
def tapeInverseOutputsInTime (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine
      (tapeRankCircuit a b rows columns wordWidth tagWidth i))
      (List.ofFn x) (some (List.ofFn (tapeInverseBits a b rows columns wordWidth tagWidth i x)))
      (24 * (publicTapeLength a b rows columns wordWidth tagWidth +
        literalBudget (publicTapeLength a b rows columns wordWidth tagWidth) columns tagWidth) ^ 2) where
  steps := NandTM2Framing.totalClock (tapeRankCircuit a b rows columns wordWidth tagWidth i)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, tapeRankCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (tapeRankCircuit a b rows columns wordWidth tagWidth i) x).evals_in_steps
  steps_le_m := rankCircuit_clock_le _ _ _

/-- The whole inverse permutation is computed on the original raw input format. -/
def tapeAllInverseOutputsInTime (a b rows columns wordWidth tagWidth : Nat)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine
      (tapeRanksCircuit a b rows columns wordWidth tagWidth))
      (List.ofFn x) (some (List.ofFn (tapeAllInverseBits a b rows columns wordWidth tagWidth x)))
      (24 * (publicTapeLength a b rows columns wordWidth tagWidth +
        allLiteralBudget (publicTapeLength a b rows columns wordWidth tagWidth) columns tagWidth) ^ 2) where
  steps := NandTM2Framing.totalClock (tapeRanksCircuit a b rows columns wordWidth tagWidth)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, tapeRanksCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (tapeRanksCircuit a b rows columns wordWidth tagWidth) x).evals_in_steps
  steps_le_m := ranksCircuit_clock_le _ _

/-- Standard mathlib polytime, with the fixed compiled literal budget charged. -/
noncomputable def tapeInverseComputableInPolyTime (a b rows columns wordWidth tagWidth : Nat)
    (i : Fin columns) :
    TM2ComputableInPolyTime
      (NandTM2.vectorEncoding (publicTapeLength a b rows columns wordWidth tagWidth)).encode
      (NandTM2.vectorEncoding columns).encode (tapeInverseBits a b rows columns wordWidth tagWidth i) where
  tm := NandTM2Framing.circuitMachine (tapeRankCircuit a b rows columns wordWidth tagWidth i)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C
    (literalBudget (publicTapeLength a b rows columns wordWidth tagWidth) columns tagWidth)) ^ 2
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine
      (tapeRankCircuit a b rows columns wordWidth tagWidth i)) (List.map id (List.ofFn x))
      (some (List.map id (List.ofFn (tapeInverseBits a b rows columns wordWidth tagWidth i x)))) _
    simpa [NandTM2.vectorEncoding] using
      tapeInverseOutputsInTime a b rows columns wordWidth tagWidth i x

/-- A real ordinary-input machine for every original-column inverse word. -/
noncomputable def tapeAllInverseComputableInPolyTime (a b rows columns wordWidth tagWidth : Nat) :
    TM2ComputableInPolyTime
      (NandTM2.vectorEncoding (publicTapeLength a b rows columns wordWidth tagWidth)).encode
      (NandTM2.vectorEncoding (columns * columns)).encode
      (tapeAllInverseBits a b rows columns wordWidth tagWidth) where
  tm := NandTM2Framing.circuitMachine (tapeRanksCircuit a b rows columns wordWidth tagWidth)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C
    (allLiteralBudget (publicTapeLength a b rows columns wordWidth tagWidth) columns tagWidth)) ^ 2
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine
      (tapeRanksCircuit a b rows columns wordWidth tagWidth)) (List.map id (List.ofFn x))
      (some (List.map id (List.ofFn (tapeAllInverseBits a b rows columns wordWidth tagWidth x)))) _
    simpa [NandTM2.vectorEncoding] using
      tapeAllInverseOutputsInTime a b rows columns wordWidth tagWidth x

/-- Polynomial graph, literal, actual control-table, and machine-clock bounds.
The control bound includes every finite callback truth table. Uniform source
code generation and the remaining Comp/Ext computation are separate obligations. -/
theorem tapeRanksCircuit_resources (a b rows columns wordWidth tagWidth : Nat) :
    let c := tapeRanksCircuit a b rows columns wordWidth tagWidth
    let m := publicTapeLength a b rows columns wordWidth tagWidth
    let L := allLiteralBudget m columns tagWidth
    c.gates ≤ (columns * columns) * gateBound columns tagWidth ∧
      NandTM2Framing.literalSize c ≤ L ∧
      (NandTM2Framing.controlDescription (NandTM2Framing.header m)
        (NandTM2Framing.suffix c)).length ≤ 433 * (L + 30) ^ 2 ∧
      NandTM2Framing.totalClock c ≤ 24 * (m + L) ^ 2 := by
  exact ⟨ranksCircuit_gates_le _ _, ranksCircuit_literalSize_le _ _,
    ranksCircuit_controlSize_le _ _, ranksCircuit_clock_le _ _⟩

end NuSeal.CompilerTagCircuit
