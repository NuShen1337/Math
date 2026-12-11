import Theoretical.Recovery.FinalRecoveryCircuitBatch

/-! # Real repeated final recovery, measured control, and exact stopped law -/
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.FinalRecoveryTM2
open Compiler CompilerSignedPayload FinalRecoveryCircuit NandArithmetic Turing FiniteRealLaw
attribute [local irreducible] batchCircuit recoveryCircuit commonExtractionCircuit SourceCircuitCompiler.commonCircuit

/-- An explicit polynomial in repetitions and the single-recovery dimensions. -/
def batchGateBound (L r d t B R : Nat) : Nat :=
  R * (gateBound L r d t B + 8 * (SourceEncoding.bitLength r d B + 1)) + 3

def batchLiteralBound (L r d t B R : Nat) : Nat :=
  let I := R * (L + (SourceEncoding.bitLength r d B + sourceDescriptionLength r d t B)) + 1
  let G := batchGateBound L r d t B R
  I + G * (2 * (I + G) + 3) +
    (SourceEncoding.bitLength r d B + 1) * (I + G + 2) + 3

def batchClockBound (L r d t B R : Nat) : Nat :=
  24 * (R * (L + (SourceEncoding.bitLength r d B + sourceDescriptionLength r d t B)) + 1 +
    batchLiteralBound L r d t B R) ^ 2

def batchControlBound (L r d t B R : Nat) : Nat :=
  434 * (batchLiteralBound L r d t B R + 30) ^ 2

variable {s m r d t B : Nat}
  (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N R : Nat)

theorem batch_gates_le :
    (batchCircuit (t := t) g N R).gates ≤ batchGateBound (compiledInputLength g N) r d t B R := by
  rw [batchCircuit_gates]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (recoveryCircuit_gates_le g N) _)) _

theorem batch_literal_le :
    NandTM2Framing.literalSize (batchCircuit (t := t) g N R) ≤
      batchLiteralBound (compiledInputLength g N) r d t B R := by
  refine (NandTM2Framing.literalSize_le (batchCircuit (t := t) g N R)).trans ?_
  unfold batchLiteralBound
  have h := batch_gates_le (t := t) g N R
  dsimp only
  gcongr

theorem batch_resources :
    let c := batchCircuit (t := t) g N R
    c.gates ≤ batchGateBound (compiledInputLength g N) r d t B R ∧
      NandTM2Framing.literalSize c ≤ batchLiteralBound (compiledInputLength g N) r d t B R ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ batchControlBound (compiledInputLength g N) r d t B R ∧
      NandTM2Framing.totalClock c ≤ batchClockBound (compiledInputLength g N) r d t B R := by
  dsimp only
  refine ⟨batch_gates_le g N R, batch_literal_le g N R, ?_, ?_⟩
  · refine (ConcreteFramedVerifierTM2.controlBits_bound _).trans ?_
    unfold batchControlBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (batch_literal_le g N R) _) 2)
  · have ht := NandTM2Framing.totalClock_le (batchCircuit (t := t) g N R) (fun _ => false)
    simp only [List.length_ofFn] at ht
    refine ht.trans ?_
    unfold batchClockBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (batch_literal_le g N R) _) 2)

def batchStoppedOutput
    (x : Fin (batchInputLength R (inputLength g N (sourceDescriptionLength r d t B))) → Bool) :
    Option (List Bool) :=
  let c := batchCircuit (t := t) g N R
  (NandTM2Framing.run (NandTM2Framing.header (batchInputLength R (inputLength g N (sourceDescriptionLength r d t B))))
    (NandTM2Framing.suffix c) (NandTM2Framing.totalClock c)
    (initList (NandTM2Framing.circuitMachine c) (List.ofFn x))).map (fun st => st.stk .output)

theorem batchStoppedOutput_eq
    (x : Fin (batchInputLength R (inputLength g N (sourceDescriptionLength r d t B))) → Bool) :
    batchStoppedOutput (t := t) g N R x = some (List.ofFn ((batchCircuit (t := t) g N R).eval x)) := by
  dsimp only [batchStoppedOutput]
  rw [NandTM2Framing.circuit_run]
  rfl

def batchMachineOutput
    (x : Fin (batchInputLength R (inputLength g N (sourceDescriptionLength r d t B))) → Bool) :
    Packet (SourceEncoding.bitLength r d B) :=
  ((batchStoppedOutput (t := t) g N R x).bind
    (NandTM2.vectorDecode (SourceEncoding.bitLength r d B + 1))).getD (fun _ => false)

theorem batchMachineOutput_eq
    (x : Fin (batchInputLength R (inputLength g N (sourceDescriptionLength r d t B))) → Bool) :
    batchMachineOutput (t := t) g N R x = (batchCircuit (t := t) g N R).eval x := by
  unfold batchMachineOutput
  rw [batchStoppedOutput_eq]
  change (NandTM2.vectorDecode _ (List.ofFn ((batchCircuit (t := t) g N R).eval x))).getD
    (fun _ => false) = _
  rw [NandTM2.vectorDecode_ofFn]
  rfl

def batchOutputsInTime
    (x : Fin (batchInputLength R (inputLength g N (sourceDescriptionLength r d t B))) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (batchCircuit (t := t) g N R))
      (List.ofFn x) (some (List.ofFn (batchMachineOutput (t := t) g N R x)))
      (batchClockBound (compiledInputLength g N) r d t B R) where
  steps := NandTM2Framing.totalClock (batchCircuit (t := t) g N R)
  evals_in_steps := by rw [batchMachineOutput_eq]; exact NandTM2Framing.circuit_run _ _
  steps_le_m := (batch_resources g N R).2.2.2

end NuSeal.FinalRecoveryTM2

namespace NuSeal.FinalRecoveryTM2
open Compiler CompilerSignedPayload FinalRecoveryCircuit NandArithmetic FiniteRealLaw
attribute [local irreducible] batchCircuit recoveryCircuit
variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

theorem batchMachineOutput_original (R : Nat) (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → RecoveryTrial g N) (seed : Bool) :
    batchMachineOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N R
      (batchInput (fun i => trialInput hN g source (trials i)) seed) =
      optionPacket (VerifiedSearch.first (originalCheck hN source)
        (List.ofFn (fun i => maskedCandidate g N (trials i)))) := by
  rw [batchMachineOutput_eq]
  exact batchCircuit_original hN g R source trials seed

/-- Arbitrary correlated repeated trials; no independence or Good predicate is needed. -/
theorem batchStoppedOutput_jointLaw {R : Nat}
    (μ : FiniteRealLaw (Fin R → RecoveryTrial g N)) (source : SourcePaddingCircuit.originalInstance N)
    (seed : Bool) (event : Option (List Bool) → Prop) :
    μ.prob (fun trials => event (batchStoppedOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N R
      (batchInput (fun i => trialInput hN g source (trials i)) seed))) =
      μ.prob (fun trials => event (some (List.ofFn (optionPacket
        (VerifiedSearch.first (originalCheck hN source)
          (List.ofFn (fun i => maskedCandidate g N (trials i)))))))) := by
  apply congrArg μ.prob
  funext trials
  rw [batchStoppedOutput_eq, ← batchMachineOutput_eq, batchMachineOutput_original]

end NuSeal.FinalRecoveryTM2
