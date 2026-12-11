import Theoretical.Circuits.FinalSourceMatrixTM2Resources
import Theoretical.Recovery.FinalSourceMatrixCircuitRecovery
import Theoretical.Probability.FiniteVariation

/-! # Actual stopped raw-matrix recovery and explicit resource polynomials

The source matrix consists of ordinary Boolean input slots. The graph depends
only on public dimensions and scale, and evaluates extraction, XOR, rows and
norm before emitting the candidate together with its computed checked flag.
-/
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.FinalSourceMatrixTM2
open Compiler CompilerSignedPayload NandArithmetic Turing FiniteRealLaw
open FinalSourceMatrixCircuit
attribute [local irreducible] recoveryCircuit commonExtractionCircuit circuit

/-- The actual input length, including raw matrix entries and the constant seed. -/
def inputBound (L r d t B : Nat) : Nat :=
  L + (SourceEncoding.bitLength r d B + (t * r + 1))

/-- Extraction, mask XOR, synthesized constants, and all raw-matrix checking gates. -/
def gateBound (L r d t B : Nat) : Nat :=
  500 * (L + 1) ^ 5 + 4 * SourceEncoding.bitLength r d B + 3 +
    FinalSourceMatrixCircuit.gateBound r d t B

def literalBound (L r d t B : Nat) : Nat :=
  literalSizeBound (inputBound L r d t B) (SourceEncoding.bitLength r d B + 1)
    (gateBound L r d t B)

def clockBound (L r d t B : Nat) : Nat :=
  timeBound (inputBound L r d t B) (SourceEncoding.bitLength r d B + 1)
    (gateBound L r d t B)

def controlBound (L r d t B : Nat) : Nat :=
  fullControlBound (inputBound L r d t B) (SourceEncoding.bitLength r d B + 1)
    (gateBound L r d t B)

variable {s m r d t B : Nat}
  (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N F : Nat)

theorem recoveryCircuit_gates_le :
    (recoveryCircuit (t := t) g N F).gates ≤ gateBound (compiledInputLength g N) r d t B := by
  rw [recoveryCircuit_gates]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (commonExtractionCircuit_input_resources g N).1 _) _) (circuit_gates_le r d t B F)

theorem recoveryCircuit_resources :
    let c := recoveryCircuit (t := t) g N F
    c.gates ≤ gateBound (compiledInputLength g N) r d t B ∧
      NandTM2Framing.literalSize c ≤ literalBound (compiledInputLength g N) r d t B ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ controlBound (compiledInputLength g N) r d t B ∧
      NandTM2Framing.totalClock c ≤ clockBound (compiledInputLength g N) r d t B :=
  circuit_resources (recoveryCircuit (t := t) g N F) (recoveryCircuit_gates_le g N F)

/-- The machine really starts with the unprocessed ordinary input list. -/
def stoppedOutput (x : Fin (recoveryInputLength g N t r) → Bool) : Option (List Bool) :=
  circuitStoppedOutput (recoveryCircuit (t := t) g N F) x

theorem stoppedOutput_eq (x : Fin (recoveryInputLength g N t r) → Bool) :
    stoppedOutput (t := t) g N F x =
      some (List.ofFn ((recoveryCircuit (t := t) g N F).eval x)) :=
  circuitStoppedOutput_eq _ _

def machineOutput (x : Fin (recoveryInputLength g N t r) → Bool) :
    Fin (SourceEncoding.bitLength r d B + 1) → Bool :=
  circuitMachineOutput (recoveryCircuit (t := t) g N F) x

theorem machineOutput_eq (x : Fin (recoveryInputLength g N t r) → Bool) :
    machineOutput (t := t) g N F x = (recoveryCircuit (t := t) g N F).eval x :=
  circuitMachineOutput_eq _ _

/-- One public clock works for all raw matrices, masks, tapes and witnesses. -/
def outputsInTime (x : Fin (recoveryInputLength g N t r) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (recoveryCircuit (t := t) g N F))
      (List.ofFn x) (some (List.ofFn (machineOutput (t := t) g N F x)))
      (clockBound (compiledInputLength g N) r d t B) :=
  circuitOutputsInTime (recoveryCircuit (t := t) g N F) (recoveryCircuit_gates_le g N F) x

end NuSeal.FinalSourceMatrixTM2

namespace NuSeal.FinalSourceMatrixTM2
open Compiler CompilerSignedPayload FinalSourceMatrixCircuit SourceEncoding SourceCircuitSemantics
open FiniteRealLaw
variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

abbrev OriginalTrial := (Fin s → Bool) × CompiledPublicData.Tape g N ×
  CompiledPublicData.Witness g N × BinaryWord (SourcePaddingCircuit.originalLength N hN) ×
    SourcePaddingCircuit.originalInstance N

/-- Assemble only actual external data; no checker descriptor or decoded word. -/
def originalInput (trial : OriginalTrial hN g) :=
  recoveryInput g N trial.2.1 trial.2.2.1 (fun i => bitToBool (trial.2.2.2.1 i))
    (SourcePaddingCircuit.matrix trial.2.2.2.2)

def originalResult (trial : OriginalTrial hN g) :
    Fin (SourcePaddingCircuit.originalLength N hN + 1) → Bool :=
  let u := CompiledSourceRecovery.extract g N trial.1 trial.2.1 trial.2.2.1 + trial.2.2.2.1
  Fin.append (fun i => bitToBool (u i)) (fun _ : Fin 1 =>
    finalSourceCheck (z := (generatedSourceParameters N hN).width - 2*N^2)
      (generatedSourceParameters N hN) (SourcePaddingCircuit.matrix trial.2.2.2.2)
      (decode (generatedSourceParameters N hN).radius u))

theorem machineOutput_original (trial : OriginalTrial hN g) :
    machineOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (generatedSourceParameters N hN).scale (originalInput hN g trial) =
      originalResult hN g trial := by
  rw [machineOutput_eq]
  exact recoveryCircuit_original_eval N hN g trial.1 trial.2.1 trial.2.2.1 trial.2.2.2.1
    (SourcePaddingCircuit.matrix trial.2.2.2.2) (SourcePaddingCircuit.matrix_binary _)

/-- Exact law on arbitrary correlated external source/trial data. -/
theorem machineOutput_jointLaw (μ : FiniteRealLaw (OriginalTrial hN g)) :
    μ.map (fun trial => machineOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (generatedSourceParameters N hN).scale (originalInput hN g trial)) =
      μ.map (originalResult hN g) :=
  congrArg μ.map (funext (machineOutput_original hN g))

theorem stoppedOutput_jointLaw (μ : FiniteRealLaw (OriginalTrial hN g))
    (event : Option (List Bool) → Prop) :
    μ.prob (fun trial => event (stoppedOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (generatedSourceParameters N hN).scale (originalInput hN g trial))) =
      μ.prob (fun trial => event (some (List.ofFn (originalResult hN g trial)))) := by
  apply congrArg μ.prob
  funext trial
  rw [stoppedOutput_eq, ← machineOutput_eq, machineOutput_original]

end NuSeal.FinalSourceMatrixTM2
