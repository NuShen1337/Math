import Theoretical.Compiler.CompilerSignedPayloadGenerated
import Theoretical.Compiler.CompilerSignedPayloadExtract

/-!
# The original RawScalarExt as an ordinary-input NAND circuit

The original extractor reads degree zero of the positive track of each actual
program input wire after undoing the signed column permutation. There is no
matrix arithmetic in this extractor. This file implements precisely those
operations and tests the resulting integer for equality to one. It applies to
every raw fixed-length tape and coefficient word, even when the answer fails
its relation or has a noncanonical sign bit for zero.
-/
namespace NuSeal.CompilerSignedPayload
open Compiler CompilerMixing NandArithmetic SourceEncoding
open scoped BigOperators

/-- One original input bit, with no semantic callback. -/
noncomputable def rawExtBitCircuit {n m : Nat} (p : PinnedProgram n m) (N : Nat) (i : Fin n) :
    Circuit (inputLength p N) 1 :=
  (generatedCoefficientCircuit p N (generatedInputColumn p N i) 0).comp
    (isPositiveOneCircuit (magnitudeWidth (p.compilerParameters N).radius))

theorem rawExtBitCircuit_eval {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : Fin n) (x : Fin (inputLength p N) → Bool) :
    (rawExtBitCircuit p N i).eval x 0 =
      p.RawScalarExt N (List.ofFn (publicInput p N x)) (scalarInput p N x) i := by
  rw [rawExtBitCircuit, Circuit.eval_comp, isPositiveOneCircuit_eval,
    generatedCoefficientCircuit_decode, rawScalarExt_coordinate]
  congr 1
  unfold signedUnpermute
  cases p.rawSigns N (List.ofFn (publicInput p N x))
    ((p.rawPermutation N (List.ofFn (publicInput p N x))).symm (generatedInputColumn p N i)) <;> rfl

/-- The actual complete original extractor over this finite canonical codec. -/
noncomputable def rawExtCircuit {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Circuit (inputLength p N) n := Circuit.bundle (rawExtBitCircuit p N)

/-- The specification invokes literal original RawScalarExt on the decoded
input, rather than introducing another extraction function. -/
noncomputable def rawExtBits {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (inputLength p N) → Bool) : Fin n → Bool :=
  p.RawScalarExt N (List.ofFn (publicInput p N x)) (scalarInput p N x)

theorem rawExtCircuit_eval {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (inputLength p N) → Bool) :
    (rawExtCircuit p N).eval x = rawExtBits p N x := by
  funext i
  simp only [rawExtCircuit, Circuit.eval_bundle, rawExtBitCircuit_eval, rawExtBits]

def rawExtGateBound (inputs columns tagWidth magnitudeWidth : Nat) : Nat :=
  inputs * (signedSelectGateBound columns tagWidth magnitudeWidth + 40 * magnitudeWidth + 20)

theorem rawExtCircuit_gates_le {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (rawExtCircuit p N).gates ≤ rawExtGateBound n (p.compilerParameters N).width
      (p.tagWidth N) (magnitudeWidth (p.compilerParameters N).radius) := by
  simp only [rawExtCircuit, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _i : Fin n, (signedSelectGateBound (p.compilerParameters N).width (p.tagWidth N)
        (magnitudeWidth (p.compilerParameters N).radius) +
          40 * magnitudeWidth (p.compilerParameters N).radius + 20) := by
      apply Finset.sum_le_sum
      intro i _
      rw [rawExtBitCircuit, Circuit.gates_comp]
      have hc := generatedCoefficientCircuit_gates_le p N (generatedInputColumn p N i) 0
      have ht := isPositiveOneCircuit_gates_le (magnitudeWidth (p.compilerParameters N).radius)
      omega
    _ = _ := by simp [rawExtGateBound]

/-- This implementation also has the original all-answer extraction guarantee. -/
theorem rawExtCircuit_accepts {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (inputLength p N) → Bool)
    (hx : p.RawScalarComp N (List.ofFn (publicInput p N x)) (scalarInput p N x)) :
    p.Accepts ((rawExtCircuit p N).eval x) := by
  rw [rawExtCircuit_eval]
  exact p.raw_scalar_every_answer_Ext N _ _ hx

end NuSeal.CompilerSignedPayload
