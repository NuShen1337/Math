import Theoretical.Compiler.CompilerMixing
import Theoretical.Source.SourceCircuitSemantics
import Theoretical.Circuits.KESelectorCircuit

/-!
# Canonical signed source words, implemented by a NAND circuit

The sign is toggled conditionally and then cleared whenever the magnitude is
zero. Consequently the all-input theorem includes both raw encodings of zero,
including when the magnitude width itself is zero. The only circuit inputs are
the flip bit and the original coefficient bits; three NAND gates derive the
constant wires from the flip input without assuming its value.
-/
namespace NuSeal.CompilerSignedPayload
open NandArithmetic SourceEncoding SourceCircuitSemantics
open scoped BigOperators

/-- Decode exactly the original ordered sign-and-magnitude coefficient. -/
def decodeWord {w : Nat} (v : Fin (w + 1) → Bool) : Int :=
  decodeCoefficient (toBinaryWord v)

/-- Canonical conditional negation: preserve every magnitude bit and suppress
negative zero, regardless of the raw sign bit. -/
def signedWord {w : Nat} (flip : Bool) (v : Fin (w + 1) → Bool) : Fin (w + 1) → Bool :=
  Fin.cases ((flip ^^ v 0) && decide (magnitude (toBinaryWord v) ≠ 0))
    (fun j => v j.succ)

@[simp] theorem signedWord_zero {w : Nat} (flip : Bool) (v : Fin (w + 1) → Bool) :
    signedWord flip v 0 = ((flip ^^ v 0) && decide (magnitude (toBinaryWord v) ≠ 0)) := rfl

@[simp] theorem signedWord_succ {w : Nat} (flip : Bool) (v : Fin (w + 1) → Bool)
    (j : Fin w) : signedWord flip v j.succ = v j.succ := rfl

/-- This statement has no canonical-input hypothesis. -/
theorem signedWord_eq_encode {w : Nat} (flip : Bool) (v : Fin (w + 1) → Bool) :
    signedWord flip v = fun j => bitToBool
      (encodeCoefficient w (CompilerMixing.signAction flip (decodeWord v)) j) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [signedWord_zero, encodeCoefficient, Fin.cases_zero, bitToBool_boolToBit]
    cases hf : flip <;> cases hs : v 0 <;>
      simp [decodeWord, decodeCoefficient, sign, CompilerMixing.signAction, hs, Nat.pos_iff_ne_zero]
  · have habs : (CompilerMixing.signAction flip (decodeWord v)).natAbs =
        magnitude (toBinaryWord v) := by
      cases flip <;> simp [CompilerMixing.signAction, decodeWord]
    simp only [signedWord_succ, encodeCoefficient, Fin.cases_succ,
      bitToBool_boolToBit, habs, magnitude_bits, bitToBool_toBinaryWord]

/-- Canonical conditional negation preserves the exact original magnitude. -/
@[simp] theorem signedWord_magnitude {w : Nat} (flip : Bool) (v : Fin (w + 1) → Bool) :
    magnitude (toBinaryWord (signedWord flip v)) = magnitude (toBinaryWord v) := by
  unfold magnitude
  have hb : (fun j : Fin w => bitToBool (toBinaryWord (signedWord flip v) j.succ)) =
      (fun j : Fin w => bitToBool (toBinaryWord v j.succ)) := by
    funext j
    simp
  rw [hb]

/-- The normalized word never represents negative zero. -/
theorem signedWord_no_negative_zero {w : Nat} (flip : Bool) (v : Fin (w + 1) → Bool) :
    sign (toBinaryWord (signedWord flip v)) = true →
      magnitude (toBinaryWord (signedWord flip v)) ≠ 0 := by
  simp only [sign, bitToBool_toBinaryWord, signedWord_zero, Bool.and_eq_true,
    decide_eq_true_eq, signedWord_magnitude]
  exact fun h => h.2

/-- Decoding the total canonical output implements the original integer sign
operation even for noncanonical raw input words. -/
@[simp] theorem signedWord_decode {w : Nat} (flip : Bool) (v : Fin (w + 1) → Bool) :
    decodeWord (signedWord flip v) = CompilerMixing.signAction flip (decodeWord v) := by
  rw [signedWord_eq_encode]
  unfold decodeWord
  rw [toBinaryWord_bitToBool]
  apply decodeCoefficient_encode
  cases flip <;> simpa [CompilerMixing.signAction] using magnitude_lt (toBinaryWord v)

/-- The little-endian word is zero exactly when every bit is false. -/
theorem wordValue_zero_iff {n : Nat} (x : Fin n → Bool) :
    wordValue x = 0 ↔ ∀ i, x i = false := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    rw [wordValue, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
    simp only [OfNat.ofNat_ne_zero, false_or, ih]
    have hb : bitValue (x 0) = 0 ↔ x 0 = false := by cases x 0 <;> decide
    rw [hb]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- The zero test uses the original source magnitude without another decoder. -/
theorem magnitude_zero_iff {w : Nat} (v : Fin (w + 1) → Bool) :
    magnitude (toBinaryWord v) = 0 ↔ ∀ j : Fin w, v j.succ = false := by
  have hb : (fun j : Fin w => bitToBool (toBinaryWord v j.succ)) =
      (fun j : Fin w => v j.succ) := by
    funext j
    exact bitToBool_toBinaryWord v j.succ
  have hm : magnitude (toBinaryWord v) = wordValue (fun j : Fin w => v j.succ) := by
    rw [wordValue_eq_bitVec]
    unfold magnitude
    rw [hb]
  rw [hm, wordValue_zero_iff]

/-- Original flip position in the exact input bundle. -/
def wordFlipSlot (w : Nat) : Fin (1 + (w + 1)) := (0 : Fin 1).castAdd (w + 1)

/-- Original coefficient position, following the sole flip input. -/
def wordBitSlot {w : Nat} (j : Fin (w + 1)) : Fin (1 + (w + 1)) := j.natAdd 1

/-- The all-zero magnitude test, with the internally synthesized one wire. -/
def wordZeroCircuit (w : Nat) : Circuit ((1 + (w + 1)) + 2) 1 :=
  Circuit.all (KESelectorCircuit.one (1 + (w + 1)))
    (fun j : Fin w => Circuit.not.relabel (fun _ => (wordBitSlot j.succ).castAdd 2))

@[simp] theorem wordZeroCircuit_eval (w : Nat) (flip : Bool) (v : Fin (w + 1) → Bool) :
    (wordZeroCircuit w).eval
      (KESelectorCircuit.pinned (Fin.append (fun _ : Fin 1 => flip) v)) 0 = true ↔
        magnitude (toBinaryWord v) = 0 := by
  rw [wordZeroCircuit, Circuit.eval_all _ _ _ (KESelectorCircuit.pinned_one _)]
  simp only [Circuit.eval_relabel, Circuit.eval_not, Function.comp_apply,
    KESelectorCircuit.pinned_left, wordBitSlot, Fin.append_right, Bool.not_eq_true']
  exact magnitude_zero_iff v |>.symm

@[simp] theorem wordZeroCircuit_gates (w : Nat) :
    (wordZeroCircuit w).gates = 3 * w := by
  simp [wordZeroCircuit]
  omega

/-- XOR the two sign inputs, then mask by the nonzero magnitude output. -/
def wordSignCircuit (w : Nat) : Circuit ((1 + (w + 1)) + 2) 1 :=
  ((Circuit.xor.relabel (fun i => if i = 0 then (wordFlipSlot w).castAdd 2
      else (wordBitSlot (0 : Fin (w + 1))).castAdd 2)).fanout
    ((wordZeroCircuit w).comp Circuit.not)).comp Circuit.and

@[simp] theorem wordSignCircuit_eval (w : Nat) (flip : Bool) (v : Fin (w + 1) → Bool) :
    (wordSignCircuit w).eval
      (KESelectorCircuit.pinned (Fin.append (fun _ : Fin 1 => flip) v)) 0 =
        ((flip ^^ v 0) && decide (magnitude (toBinaryWord v) ≠ 0)) := by
  rw [wordSignCircuit, Circuit.eval_andPair]
  simp only [Circuit.eval_relabel, Circuit.eval_xor, Function.comp_apply, ↓reduceIte, KESelectorCircuit.pinned_left,
    wordFlipSlot, wordBitSlot, Fin.append_left,
    Circuit.eval_comp, Circuit.eval_not]
  have hz := wordZeroCircuit_eval w flip v
  have hnonzero : (!(wordZeroCircuit w).eval
      (KESelectorCircuit.pinned (Fin.append (fun _ : Fin 1 => flip) v)) 0) =
        decide (magnitude (toBinaryWord v) ≠ 0) := by
    cases h : (wordZeroCircuit w).eval
      (KESelectorCircuit.pinned (Fin.append (fun _ : Fin 1 => flip) v)) 0 <;> simp_all
  rw [hnonzero]
  congr 1
  simp

@[simp] theorem wordSignCircuit_gates (w : Nat) :
    (wordSignCircuit w).gates = 3 * w + 7 := by
  simp [wordSignCircuit]
  omega

/-- Output the canonical sign followed by unchanged original magnitude wires. -/
def signedWordPinnedCircuit (w : Nat) : Circuit ((1 + (w + 1)) + 2) (w + 1) :=
  Circuit.bundle (Fin.cases (wordSignCircuit w)
    (fun j => Circuit.select (fun _ : Fin 1 => (wordBitSlot j.succ).castAdd 2)))

@[simp] theorem signedWordPinnedCircuit_eval (w : Nat) (flip : Bool)
    (v : Fin (w + 1) → Bool) :
    (signedWordPinnedCircuit w).eval
      (KESelectorCircuit.pinned (Fin.append (fun _ : Fin 1 => flip) v)) = signedWord flip v := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [signedWordPinnedCircuit, signedWord, wordBitSlot]

@[simp] theorem signedWordPinnedCircuit_gates (w : Nat) :
    (signedWordPinnedCircuit w).gates = 3 * w + 7 := by
  simp [signedWordPinnedCircuit, Circuit.gates_bundle, Fin.sum_univ_succ]

/-- An actual NAND DAG with precisely one flip and one raw coefficient as input. -/
def signedWordCircuit (w : Nat) : Circuit (1 + (w + 1)) (w + 1) :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants (wordFlipSlot w))).comp
    (signedWordPinnedCircuit w)

/-- Exact all-input evaluation, with no pre-pinned constants or sign assumption. -/
@[simp] theorem signedWordCircuit_eval (w : Nat) (flip : Bool) (v : Fin (w + 1) → Bool) :
    (signedWordCircuit w).eval (Fin.append (fun _ : Fin 1 => flip) v) = signedWord flip v := by
  simp only [signedWordCircuit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    KESelectorCircuit.constants_eval, Function.comp_id]
  exact signedWordPinnedCircuit_eval w flip v

/-- Linear NAND gate count, including the three gates deriving constants. -/
@[simp] theorem signedWordCircuit_gates (w : Nat) :
    (signedWordCircuit w).gates = 3 * w + 10 := by
  simp [signedWordCircuit]
  omega

/-- The actual circuit returns the original canonical coefficient encoding. -/
theorem signedWordCircuit_eval_encode (w : Nat) (flip : Bool) (v : Fin (w + 1) → Bool) :
    (signedWordCircuit w).eval (Fin.append (fun _ : Fin 1 => flip) v) =
      fun j => bitToBool (encodeCoefficient w (CompilerMixing.signAction flip (decodeWord v)) j) := by
  rw [signedWordCircuit_eval, signedWord_eq_encode]

end NuSeal.CompilerSignedPayload
