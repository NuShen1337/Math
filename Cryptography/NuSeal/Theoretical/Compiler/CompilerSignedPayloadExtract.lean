import Theoretical.Compiler.CompilerSignedPayloadWord
import Theoretical.Compiler.CompilerDescription
import Theoretical.Source.SourceCircuitSums

set_option backward.isDefEq.respectTransparency false

/-!
# Positive-one NAND test and the original scalar extractor coordinate

The Boolean test reads an unrestricted source sign-and-magnitude word. Its
constants are synthesized from the existing sign wire, and the empty magnitude
case is always rejected. The coordinate theorem unfolds the actual original
extractor, including its signed inverse column permutation.
-/
namespace NuSeal.CompilerSignedPayload
open NandArithmetic SourceEncoding SourceCircuitSemantics Compiler

/-- Decoding to positive one requires an unset sign and magnitude exactly one. -/
theorem decodeWord_eq_one_iff {w : Nat} (v : Fin (w + 1) → Bool) :
    decodeWord v = 1 ↔ v 0 = false ∧ wordValue (fun j : Fin w => v j.succ) = 1 := by
  have hb : (fun j : Fin w => bitToBool (toBinaryWord v j.succ)) =
      (fun j : Fin w => v j.succ) := by
    funext j
    exact bitToBool_toBinaryWord v j.succ
  have hm : magnitude (toBinaryWord v) = wordValue (fun j : Fin w => v j.succ) := by
    rw [wordValue_eq_bitVec]
    unfold magnitude
    rw [hb]
  cases hs : v 0 <;>
    simp [decodeWord, decodeCoefficient, sign, hs, hm]
  omega

/-- The source word with no magnitude bits cannot represent positive one. -/
@[simp] theorem decodeWord_zero_ne_one (v : Fin (0 + 1) → Bool) : decodeWord v ≠ 1 := by
  rw [ne_eq, decodeWord_eq_one_iff]
  simp [wordValue]

/-- Test the sign and an unsigned comparison against one using synthesized pins. -/
def isPositiveOnePinnedCircuit : (w : Nat) → Circuit ((w + 1) + 2) 1
  | 0 => Circuit.select (fun _ => KESelectorCircuit.zero 1)
  | w + 1 =>
    ((Circuit.not.relabel (fun _ => (0 : Fin ((w + 1) + 1)).castAdd 2)).fanout
      (Circuit.checkEQ (KESelectorCircuit.one ((w + 1) + 1))
        (Circuit.select (fun j : Fin (w + 1) => j.succ.castAdd 2))
        (Circuit.constWord (KESelectorCircuit.one ((w + 1) + 1)) (w + 1) 1))).comp
          Circuit.and

@[simp] theorem isPositiveOnePinnedCircuit_eval (w : Nat) (v : Fin (w + 1) → Bool) :
    (isPositiveOnePinnedCircuit w).eval (KESelectorCircuit.pinned v) 0 =
      decide (decodeWord v = 1) := by
  cases w with
  | zero => simp [isPositiveOnePinnedCircuit, decodeWord_zero_ne_one]
  | succ w =>
    apply Bool.eq_iff_iff.mpr
    rw [isPositiveOnePinnedCircuit, Circuit.eval_andPair, Bool.and_eq_true]
    simp only [Circuit.eval_relabel, Circuit.eval_not, Function.comp_apply,
      KESelectorCircuit.pinned_left, Bool.not_eq_true', decide_eq_true_eq]
    rw [Circuit.eval_checkEQ _ _ _ _ (KESelectorCircuit.pinned_one v),
      Circuit.constWord_value _ _ _ _ (KESelectorCircuit.pinned_one v)
        (by have h := Nat.lt_two_pow_self (n := w + 1); omega)]
    simpa [Function.comp_def] using (decodeWord_eq_one_iff v).symm

/-- An ordinary-input NAND graph, with no pre-pinned true or false inputs. -/
def isPositiveOneCircuit (w : Nat) : Circuit (w + 1) 1 :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants (0 : Fin (w + 1)))).comp
    (isPositiveOnePinnedCircuit w)

/-- Exact positive-one test on every raw source word, including negative zero. -/
@[simp] theorem isPositiveOneCircuit_eval (w : Nat) (v : Fin (w + 1) → Bool) :
    (isPositiveOneCircuit w).eval v 0 = decide (decodeWord v = 1) := by
  simp only [isPositiveOneCircuit, Circuit.eval_comp, Circuit.eval_fanout,
    Circuit.eval_select, KESelectorCircuit.constants_eval, Function.comp_id]
  exact isPositiveOnePinnedCircuit_eval w v

@[simp] theorem isPositiveOneCircuit_gates_zero : (isPositiveOneCircuit 0).gates = 3 := by
  simp [isPositiveOneCircuit, isPositiveOnePinnedCircuit]

@[simp] theorem isPositiveOneCircuit_gates_succ (w : Nat) :
    (isPositiveOneCircuit (w + 1)).gates = 40 * (w + 1) + 10 := by
  simp [isPositiveOneCircuit, isPositiveOnePinnedCircuit]
  omega

/-- Linear size, charging the sign test and the three constant-generating gates. -/
theorem isPositiveOneCircuit_gates_le (w : Nat) :
    (isPositiveOneCircuit w).gates ≤ 40 * w + 20 := by
  cases w <;> simp

/-- The original program input wire, in its positive Boolean-track matrix column. -/
def generatedInputColumn {n m : Nat} (p : PinnedProgram n m) (N : Nat) (i : Fin n) :
    p.GeneratedColumn N := .inl (.inl (.inl (p.program.inputWire i)))

/-- Unfolding the original scalar extractor selects the inverse-ranked original
positive input track and applies the matching public sign before testing one. -/
theorem rawScalarExt_coordinate {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (v : p.ScalarAnswer N) (i : Fin n) :
    p.RawScalarExt N bits v i =
      decide (CompilerMixing.signAction
        (p.rawSigns N bits ((p.rawPermutation N bits).symm (generatedInputColumn p N i)))
        (v (((p.rawPermutation N bits).symm (generatedInputColumn p N i)), 0)) = 1) := by
  unfold PinnedProgram.RawScalarExt PinnedProgram.RawExt PinnedProgram.GeneratedExt
    PinnedProgram.MatrixExt PinnedProgram.Ext
  rw [NandProgram.inputView_inputWire]
  simp only [extract, extractAll, CompilerMatrix.vectorAnswer,
    CompilerMixing.signedUnpermute, generatedInputColumn]
  have hs (b : Bool) (f : Fin 256 → Int) :
      CompilerMixing.signAction b f 0 = CompilerMixing.signAction b (f 0) := by
    cases b <;> rfl
  rw [hs]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, CompilerExpansion.unflattenVector]

end NuSeal.CompilerSignedPayload
