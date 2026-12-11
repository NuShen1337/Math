import Theoretical.Compiler.CompilerSignedPayloadCircuit
import Theoretical.Compiler.CompilerExpansion

/-!
# Signed payload circuits at the original generated layout

Input bits are the original public tape followed by the original source
sign-and-magnitude coefficient layout. Every raw coefficient word is decoded,
and every tag collision is allowed. The output words use the original canonical
coefficient encoder after the original signed inverse permutation.
-/
noncomputable section
namespace NuSeal.CompilerSignedPayload
open Compiler CompilerMixing CompilerTagCircuit NandArithmetic SourceEncoding SourceCircuitSemantics

abbrev payloadLength {n m : Nat} (p : PinnedProgram n m) (N : Nat) : Nat :=
  SourceEncoding.bitLength (p.compilerParameters N).width 256 (p.compilerParameters N).radius

abbrev inputLength {n m : Nat} (p : PinnedProgram n m) (N : Nat) : Nat :=
  p.rawTapeLength N + payloadLength p N

def publicInput {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (inputLength p N) → Bool) : Fin (p.rawTapeLength N) → Bool :=
  fun j => x (j.castAdd (payloadLength p N))

def coefficientSlots {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (j : Fin (p.compilerParameters N).width) (k : Fin 256)
    (b : Fin (magnitudeWidth (p.compilerParameters N).radius + 1)) : Fin (inputLength p N) :=
  (coefficientBitIndex j k b).natAdd (p.rawTapeLength N)

def signSlots {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (j : Fin (p.compilerParameters N).width) : Fin (inputLength p N) :=
  (tapeSeed (p.compilerParameters N).identityRows (p.compilerParameters N).fillerColumns
    (p.compilerParameters N).k (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N) j).castAdd
      (payloadLength p N)

/-- Read the actual finite answer coefficient at the original column layout. -/
noncomputable def scalarInput {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (inputLength p N) → Bool) : p.ScalarAnswer N :=
  fun ik => decodeWord (x ∘ coefficientSlots p N (p.generatedColumnLayout N ik.1) ik.2)

noncomputable def generatedCoefficientCircuit {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (k : Fin 256) :
    Circuit (inputLength p N) (magnitudeWidth (p.compilerParameters N).radius + 1) :=
  signedSelectCircuit (signSlots p N (p.generatedColumnLayout N i))
    ((generatedRankCircuit p N i).relabel (fun j => j.castAdd (payloadLength p N)))
    (signSlots p N) (fun j => coefficientSlots p N j k)

theorem signSlots_eval {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (inputLength p N) → Bool) (j : Fin (p.compilerParameters N).width) :
    x (signSlots p N j) = tapeSigns (List.ofFn (publicInput p N x))
      (p.compilerParameters N).identityRows (p.compilerParameters N).fillerColumns
      (p.compilerParameters N).k (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N) j := by
  have hb : signBitOffset (p.compilerParameters N).identityRows
      (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
      (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N) j.val < p.rawTapeLength N :=
    signBitOffset_in_tape _ _ _ _ _ _ j.val j.isLt
  simp only [tapeSigns, List.getElem?_ofFn, dite_eq_left hb, Option.getD_some]
  rfl

/-- All-input exact word semantics, using the rank selected on the public prefix. -/
theorem generatedCoefficientCircuit_eval {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (k : Fin 256) (x : Fin (inputLength p N) → Bool) :
    (generatedCoefficientCircuit p N i k).eval x =
      signedWord (x (signSlots p N (generatedInversePosition p N i (publicInput p N x))))
        (x ∘ coefficientSlots p N (generatedInversePosition p N i (publicInput p N x)) k) := by
  apply signedSelectCircuit_eval
  rw [Circuit.eval_relabel]
  rfl

/-- The actual decoded output equals original signedUnpermute, coefficient by
coefficient, including arbitrary signs, negative zero, and colliding tags. -/
theorem generatedCoefficientCircuit_decode {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (k : Fin 256) (x : Fin (inputLength p N) → Bool) :
    decodeWord ((generatedCoefficientCircuit p N i k).eval x) =
      signedUnpermute (p.rawPermutation N (List.ofFn (publicInput p N x)))
        (p.rawSigns N (List.ofFn (publicInput p N x)))
        (CompilerExpansion.unflattenVector (scalarInput p N x)) i k := by
  rw [generatedCoefficientCircuit_eval, signedWord_decode, signSlots_eval p N x,
    signedUnpermute_generatedInversePosition]
  cases tapeSigns (List.ofFn (publicInput p N x))
    (p.compilerParameters N).identityRows (p.compilerParameters N).fillerColumns
    (p.compilerParameters N).k (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)
    (generatedInversePosition p N i (publicInput p N x)) <;>
    simp [signAction, CompilerExpansion.unflattenVector, scalarInput]

/-- Exact canonical bits, rather than only decoded equality. -/
theorem generatedCoefficientCircuit_encode {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (k : Fin 256) (x : Fin (inputLength p N) → Bool) :
    (generatedCoefficientCircuit p N i k).eval x = fun b => bitToBool
      (encodeCoefficient (magnitudeWidth (p.compilerParameters N).radius)
        (signedUnpermute (p.rawPermutation N (List.ofFn (publicInput p N x)))
          (p.rawSigns N (List.ofFn (publicInput p N x)))
          (CompilerExpansion.unflattenVector (scalarInput p N x)) i k) b) := by
  rw [← generatedCoefficientCircuit_decode]
  rw [generatedCoefficientCircuit_eval, signedWord_decode, signedWord_eq_encode]

/-- Polynomial bound, with the input's actual tag width and magnitude width. -/
theorem generatedCoefficientCircuit_gates_le {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (k : Fin 256) :
    (generatedCoefficientCircuit p N i k).gates ≤
      signedSelectGateBound (p.compilerParameters N).width (p.tagWidth N)
        (magnitudeWidth (p.compilerParameters N).radius) := by
  rw [generatedCoefficientCircuit, signedSelectCircuit_gates, Circuit.gates_relabel]
  have hr : (generatedRankCircuit p N i).gates ≤
      CompilerTagCircuit.gateBound (p.compilerParameters N).width (p.tagWidth N) :=
    rankCircuit_gates_le _ _ _
  unfold signedSelectGateBound
  gcongr

end NuSeal.CompilerSignedPayload
