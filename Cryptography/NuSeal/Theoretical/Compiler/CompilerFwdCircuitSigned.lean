import Theoretical.Compiler.CompilerFwdCircuitCommon
import Theoretical.Compiler.CompilerCompCircuitColumns

set_option backward.isDefEq.respectTransparency false

/-! # Original sorted-position signs and canonical Fwd coefficient words -/
noncomputable section
namespace NuSeal.CompilerFwdCircuit
open Compiler CompilerCompCircuit CompilerMatrix NandArithmetic SourceEncoding
open CompilerMixing CompilerSignedPayload
open scoped BigOperators

def parameterSignedForward (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v))
    (bits : List Bool) (assignment : Fin p.v → Bool) : Fin p.width → Fin 256 → Int :=
  fun j k => signAction (parameterSigns p bits j)
    (parameterForward p clauses assignment (parameterPermutation p bits j) k)

def signSlot {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (j : Fin (params g N).width) :
    Fin (workLength g N+payloadLength g N) :=
  (tapeSlot g N (CompilerTagCircuit.tapeSeed (params g N).identityRows (params g N).fillerColumns
    (params g N).k (params g N).width ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) j)).castAdd
      (payloadLength g N)

def tagSlots {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (j : Fin (params g N).width)
    (b : Fin ((commonProgram g).tagWidth N)) : Fin (workLength g N+payloadLength g N) :=
  (tapeSlot g N (CompilerTagCircuit.tapeTagSlots (params g N).identityRows (params g N).fillerColumns
    (params g N).k (params g N).width ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) j b)).castAdd
      (payloadLength g N)

def unmixedBits {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) : Fin (workLength g N+payloadLength g N) → Bool :=
  (unmixedCircuit g N).eval (evaluationBits g N code tape point)

theorem unmixedBits_sign {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) (j : Fin (params g N).width) :
    unmixedBits g N code tape point (signSlot g N j) = parameterSigns (params g N) (List.ofFn tape) j := by
  simp only [unmixedBits, signSlot, unmixedCircuit_raw, evaluationBits_tape]
  unfold parameterSigns tapeSigns
  have h := (CompilerTagCircuit.tapeSeed (params g N).identityRows (params g N).fillerColumns
    (params g N).k (params g N).width ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) j).isLt
  simp only [List.getElem?_ofFn]
  split
  · rfl
  · rename_i hn
    exact False.elim (hn h)

theorem unmixedBits_permutation {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) :
    tagPermutation (fun j => wordValue (unmixedBits g N code tape point ∘ tagSlots g N j)) =
      parameterPermutation (params g N) (List.ofFn tape) := by
  simp only [unmixedBits, tagSlots, Function.comp_def, unmixedCircuit_raw, evaluationBits_tape]
  exact CompilerTagCircuit.tapeTagSlots_permutation _ _ _ _ _ _ tape

/-- Forward, not inverse, selection of the original encoded word. The sign is
read at the sorted position, then the actual signed-word DAG clears negative zero. -/
def signedCoefficientCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (j : Fin (params g N).width) (k : Fin 256) :
    Circuit (workLength g N+payloadLength g N) (width g N+1) :=
  ((Circuit.select (fun _ : Fin 1 => signSlot g N j)).fanout
    (forwardWord ((one g N).castAdd (payloadLength g N)) ((one g N).castAdd (payloadLength g N))
      (tagSlots g N) j (fun col => payloadSlot g N col k))).comp (signedWordCircuit (width g N))

theorem decode_encoded {w : Nat} (z : Int) (hz : z.natAbs < 2^w) :
    decodeWord (fun b => bitToBool (encodeCoefficient w z b)) = z := by
  unfold decodeWord
  rw [SourceCircuitSemantics.toBinaryWord_bitToBool, decodeCoefficient_encode _ _ hz]

theorem signedCoefficientCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) (j : Fin (params g N).width) (k : Fin 256) :
    (signedCoefficientCircuit g N j k).eval (unmixedBits g N code tape point) = fun b =>
      bitToBool (encodeCoefficient (width g N)
        (parameterSignedForward (params g N) (commonClauseTable g code) (List.ofFn tape)
          (g.program.eval (evaluatorInputs code point)) j k) b) := by
  have ho : unmixedBits g N code tape point ((one g N).castAdd (payloadLength g N)) = true := by
    simp [unmixedBits]
  simp only [signedCoefficientCircuit, Circuit.eval_comp, Circuit.eval_fanout,
    Circuit.eval_select, Function.comp_def]
  rw [forwardWord_eval _ _ _ _ _ _ ho, unmixedBits_permutation]
  have hw : unmixedBits g N code tape point ∘
      payloadSlot g N (parameterPermutation (params g N) (List.ofFn tape) j) k =
      fun b => bitToBool (encodeCoefficient (width g N)
        (parameterForward (params g N) (commonClauseTable g code)
          (g.program.eval (evaluatorInputs code point))
            (parameterPermutation (params g N) (List.ofFn tape) j) k) b) := by
    rw [Function.comp_def, unmixedBits, unmixedCircuit_word, unmixedWord_eval]
  rw [hw, unmixedBits_sign, signedWordCircuit_eval_encode, decode_encoded]
  · rfl
  · have h := parameterForward_abs_le (params g N) (commonClauseTable g code)
      (g.program.eval (evaluatorInputs code point))
      (parameterPermutation (params g N) (List.ofFn tape) j) k
    have hn : (parameterForward (params g N) (commonClauseTable g code)
        (g.program.eval (evaluatorInputs code point))
        (parameterPermutation (params g N) (List.ofFn tape) j) k).natAbs ≤ (params g N).radius := by
      exact_mod_cast (show ((parameterForward (params g N) (commonClauseTable g code)
        (g.program.eval (evaluatorInputs code point))
        (parameterPermutation (params g N) (List.ofFn tape) j) k).natAbs : Int) ≤
          ((params g N).radius : Int) by simpa only [Int.natCast_natAbs] using h)
    exact hn.trans_lt (radius_lt_two_pow_width _)

def signedCoefficientGateBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  forwardGateBound (params g N).width ((commonProgram g).tagWidth N) (width g N+1) + 3*width g N+10

theorem signedCoefficientCircuit_gates_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (j : Fin (params g N).width) (k : Fin 256) :
    (signedCoefficientCircuit g N j k).gates ≤ signedCoefficientGateBound g N := by
  simp only [signedCoefficientCircuit, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, Nat.zero_add, signedWordCircuit_gates]
  have h := forwardWord_gates_le ((one g N).castAdd (payloadLength g N))
    ((one g N).castAdd (payloadLength g N)) (tagSlots g N) j (fun col => payloadSlot g N col k)
  unfold signedCoefficientGateBound
  omega

end NuSeal.CompilerFwdCircuit
