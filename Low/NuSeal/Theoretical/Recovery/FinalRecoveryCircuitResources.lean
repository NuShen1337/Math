import Theoretical.Recovery.FinalRecoveryCircuit

/-! # Measured resource polynomials for the combined final-recovery machine

Every bound depends only on the original extractor input length and public
source dimensions. Matrices, threshold descriptors, sampled codes, masks,
tapes, and witness values never appear in the graph or finite-control budget.
-/
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.FinalRecoveryCircuit
open Compiler CompilerSignedPayload NandArithmetic
attribute [local irreducible] recoveryCircuit commonExtractionCircuit SourceCircuitCompiler.commonCircuit

/-- Degree-three universal-source gate expression in capacity and wire width. -/
def sourceGateBound (r d t B : Nat) : Nat :=
  let P := SourceCircuit.sourcePad r d t B
  let W := SourceCircuit.inputs r d B + P
  P * (6 * W ^ 2 + 16 * W + 5) + (3 * W ^ 2 + 8 * W + 4)

theorem sourceCircuit_gates_le (r d t B : Nat) :
    (sourceCircuit r d t B).gates ≤ sourceGateBound r d t B :=
  SourceCircuitCompiler.commonGraph_gates_le r d t B

/-- Explicit polynomial; the extractor contributes degree five in L. -/
def gateBound (L r d t B : Nat) : Nat :=
  500 * (L + 1) ^ 5 + 4 * SourceEncoding.bitLength r d B + 3 + sourceGateBound r d t B

def literalBound (L r d t B : Nat) : Nat :=
  let I := L + (SourceEncoding.bitLength r d B + sourceDescriptionLength r d t B)
  let G := gateBound L r d t B
  I + G * (2 * (I + G) + 3) +
    (SourceEncoding.bitLength r d B + 1) * (I + G + 2) + 3

def clockBound (L r d t B : Nat) : Nat :=
  24 * (L + (SourceEncoding.bitLength r d B + sourceDescriptionLength r d t B) +
    literalBound L r d t B) ^ 2

def controlBound (L r d t B : Nat) : Nat :=
  434 * (literalBound L r d t B + 30) ^ 2

theorem recoveryCircuit_gates_le {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat) :
    (recoveryCircuit (t := t) g N).gates ≤ gateBound (compiledInputLength g N) r d t B := by
  rw [recoveryCircuit_gates]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (commonExtractionCircuit_input_resources g N).1 _) _)
    (sourceCircuit_gates_le r d t B)

theorem recoveryCircuit_literal_le {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat) :
    NandTM2Framing.literalSize (recoveryCircuit (t := t) g N) ≤
      literalBound (compiledInputLength g N) r d t B := by
  refine (NandTM2Framing.literalSize_le (recoveryCircuit (t := t) g N)).trans ?_
  unfold literalBound
  have h := recoveryCircuit_gates_le (t := t) g N
  dsimp only
  gcongr

theorem recoveryCircuit_resources {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat) :
    let c := recoveryCircuit (t := t) g N
    c.gates ≤ gateBound (compiledInputLength g N) r d t B ∧
      NandTM2Framing.literalSize c ≤ literalBound (compiledInputLength g N) r d t B ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ controlBound (compiledInputLength g N) r d t B ∧
      NandTM2Framing.totalClock c ≤ clockBound (compiledInputLength g N) r d t B := by
  dsimp only
  refine ⟨recoveryCircuit_gates_le g N, recoveryCircuit_literal_le g N, ?_, ?_⟩
  · refine (ConcreteFramedVerifierTM2.controlBits_bound _).trans ?_
    unfold controlBound
    have h := recoveryCircuit_literal_le (t := t) g N
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 30) 2)
  · have ht := NandTM2Framing.totalClock_le (recoveryCircuit (t := t) g N) (fun _ => false)
    simp only [List.length_ofFn] at ht
    refine ht.trans ?_
    unfold clockBound
    have h := recoveryCircuit_literal_le (t := t) g N
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left h _) 2)

end NuSeal.FinalRecoveryCircuit
