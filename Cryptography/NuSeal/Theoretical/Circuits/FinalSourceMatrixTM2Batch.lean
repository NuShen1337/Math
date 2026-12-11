import Theoretical.Circuits.FinalSourceMatrixTM2
import Theoretical.Recovery.FinalRecoveryCircuitBatch

/-! # Raw-matrix repeated recovery with actual first-verified NAND selection

Each ordinary input block contains only tape, witness, mask and raw matrix bits.
A fixed circuit runs each recovery and the existing eight-NAND-per-bit selector.
Every gate, program write, finite-control table and run step is charged.
-/
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.FinalSourceMatrixTM2
open Compiler CompilerSignedPayload NandArithmetic FinalRecoveryCircuit Turing
open scoped BigOperators
attribute [local irreducible] FinalSourceMatrixCircuit.recoveryCircuit commonExtractionCircuit

/-- A real checked recovery per block, followed by the real first-flag mux fold. -/
def batchCircuit {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N F R : Nat) :
    Circuit (batchInputLength R (FinalSourceMatrixCircuit.recoveryInputLength g N t r))
      (SourceEncoding.bitLength r d B + 1) :=
  firstPacketCircuit (Fin.last _) (fun i : Fin R =>
    (FinalSourceMatrixCircuit.recoveryCircuit (t := t) g N F).relabel (blockSlot i))

theorem batchCircuit_eval {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N F R : Nat)
    (x : Fin R → Fin (FinalSourceMatrixCircuit.recoveryInputLength g N t r) → Bool)
    (seed : Bool) :
    (batchCircuit (t := t) g N F R).eval (batchInput x seed) =
      firstPackets (List.ofFn (fun i =>
        (FinalSourceMatrixCircuit.recoveryCircuit (t := t) g N F).eval (x i))) := by
  simp only [batchCircuit, firstPacketCircuit_eval, Circuit.eval_relabel, batchInput_block]

theorem batchCircuit_gates {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N F R : Nat) :
    (batchCircuit (t := t) g N F R).gates =
      R * ((FinalSourceMatrixCircuit.recoveryCircuit (t := t) g N F).gates +
        8 * (SourceEncoding.bitLength r d B + 1)) + 3 := by
  simp only [batchCircuit, firstPacketCircuit_gates, Circuit.gates_relabel,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

def batchGateBound (L r d t B R : Nat) : Nat :=
  R * (gateBound L r d t B + 8 * (SourceEncoding.bitLength r d B + 1)) + 3

def batchLiteralBound (L r d t B R : Nat) : Nat :=
  literalSizeBound (batchInputLength R (inputBound L r d t B))
    (SourceEncoding.bitLength r d B + 1) (batchGateBound L r d t B R)

def batchClockBound (L r d t B R : Nat) : Nat :=
  timeBound (batchInputLength R (inputBound L r d t B))
    (SourceEncoding.bitLength r d B + 1) (batchGateBound L r d t B R)

def batchControlBound (L r d t B R : Nat) : Nat :=
  fullControlBound (batchInputLength R (inputBound L r d t B))
    (SourceEncoding.bitLength r d B + 1) (batchGateBound L r d t B R)

variable {s m r d t B : Nat}
  (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N F R : Nat)

theorem batch_gates_le :
    (batchCircuit (t := t) g N F R).gates ≤ batchGateBound (compiledInputLength g N) r d t B R := by
  rw [batchCircuit_gates]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (recoveryCircuit_gates_le g N F) _)) _

theorem batch_resources :
    let c := batchCircuit (t := t) g N F R
    c.gates ≤ batchGateBound (compiledInputLength g N) r d t B R ∧
      NandTM2Framing.literalSize c ≤ batchLiteralBound (compiledInputLength g N) r d t B R ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ batchControlBound (compiledInputLength g N) r d t B R ∧
      NandTM2Framing.totalClock c ≤ batchClockBound (compiledInputLength g N) r d t B R :=
  circuit_resources (batchCircuit (t := t) g N F R) (batch_gates_le g N F R)

def batchStoppedOutput
    (x : Fin (batchInputLength R (FinalSourceMatrixCircuit.recoveryInputLength g N t r)) → Bool) :
    Option (List Bool) :=
  circuitStoppedOutput (batchCircuit (t := t) g N F R) x

theorem batchStoppedOutput_eq
    (x : Fin (batchInputLength R (FinalSourceMatrixCircuit.recoveryInputLength g N t r)) → Bool) :
    batchStoppedOutput (t := t) g N F R x =
      some (List.ofFn ((batchCircuit (t := t) g N F R).eval x)) :=
  circuitStoppedOutput_eq _ _

def batchMachineOutput
    (x : Fin (batchInputLength R (FinalSourceMatrixCircuit.recoveryInputLength g N t r)) → Bool) :
    Packet (SourceEncoding.bitLength r d B) :=
  circuitMachineOutput (batchCircuit (t := t) g N F R) x

theorem batchMachineOutput_eq
    (x : Fin (batchInputLength R (FinalSourceMatrixCircuit.recoveryInputLength g N t r)) → Bool) :
    batchMachineOutput (t := t) g N F R x = (batchCircuit (t := t) g N F R).eval x :=
  circuitMachineOutput_eq _ _

def batchOutputsInTime
    (x : Fin (batchInputLength R (FinalSourceMatrixCircuit.recoveryInputLength g N t r)) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (batchCircuit (t := t) g N F R))
      (List.ofFn x) (some (List.ofFn (batchMachineOutput (t := t) g N F R x)))
      (batchClockBound (compiledInputLength g N) r d t B R) :=
  circuitOutputsInTime (batchCircuit (t := t) g N F R) (batch_gates_le g N F R) x

end NuSeal.FinalSourceMatrixTM2

namespace NuSeal.FinalSourceMatrixTM2
open Compiler CompilerSignedPayload FinalRecoveryCircuit SourceEncoding SourceCircuitSemantics
open FiniteRealLaw
attribute [local irreducible] batchCircuit FinalSourceMatrixCircuit.recoveryCircuit
variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

/-- Only the raw matrix entries are copied into a trial's source input block. -/
def trialInput (source : SourcePaddingCircuit.originalInstance N) (trial : RecoveryTrial g N) :=
  FinalSourceMatrixCircuit.recoveryInput g N trial.2.1 trial.2.2.1
    (fun i => bitToBool (trial.2.2.2 i)) (SourcePaddingCircuit.matrix source)

theorem recoveryCircuit_checked (source : SourcePaddingCircuit.originalInstance N)
    (trial : RecoveryTrial g N) :
    (FinalSourceMatrixCircuit.recoveryCircuit (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (generatedSourceParameters N hN).scale).eval (trialInput hN g source trial) =
      packet (maskedCandidate g N trial) (originalCheck hN source (maskedCandidate g N trial)) := by
  unfold trialInput
  rw [FinalSourceMatrixCircuit.recoveryCircuit_original_eval
    (z := (generatedSourceParameters N hN).width - 2*N^2)
    N hN g trial.1 trial.2.1 trial.2.2.1 trial.2.2.2
      (SourcePaddingCircuit.matrix source) (SourcePaddingCircuit.matrix_binary source)]
  unfold packet originalCheck maskedCandidate
  rw [toBinaryWord_bitToBool (CompiledSourceRecovery.extract g N trial.1 trial.2.1 trial.2.2.1 + trial.2.2.2)]

/-- Exact first verified candidate, including empty lists and malformed witnesses. -/
theorem batchCircuit_original (R : Nat) (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → RecoveryTrial g N) (seed : Bool) :
    (batchCircuit (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (generatedSourceParameters N hN).scale R).eval
      (batchInput (fun i => trialInput hN g source (trials i)) seed) =
      optionPacket (VerifiedSearch.first (originalCheck hN source)
        (List.ofFn (fun i => maskedCandidate g N (trials i)))) := by
  rw [batchCircuit_eval]
  simp only [recoveryCircuit_checked]
  simpa only [List.map_ofFn, Function.comp_def] using
    firstPackets_checked (originalCheck hN source) (List.ofFn (fun i => maskedCandidate g N (trials i)))

theorem batchMachineOutput_original (R : Nat) (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → RecoveryTrial g N) (seed : Bool) :
    batchMachineOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (generatedSourceParameters N hN).scale R
      (batchInput (fun i => trialInput hN g source (trials i)) seed) =
      optionPacket (VerifiedSearch.first (originalCheck hN source)
        (List.ofFn (fun i => maskedCandidate g N (trials i)))) := by
  rw [batchMachineOutput_eq]
  exact batchCircuit_original hN g R source trials seed

/-- The complete stopped-stack law is unchanged for arbitrary correlated trials. -/
theorem batchStoppedOutput_jointLaw {R : Nat}
    (μ : FiniteRealLaw (Fin R → RecoveryTrial g N)) (source : SourcePaddingCircuit.originalInstance N)
    (seed : Bool) (event : Option (List Bool) → Prop) :
    μ.prob (fun trials => event (batchStoppedOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (generatedSourceParameters N hN).scale R
      (batchInput (fun i => trialInput hN g source (trials i)) seed))) =
      μ.prob (fun trials => event (some (List.ofFn (optionPacket
        (VerifiedSearch.first (originalCheck hN source)
          (List.ofFn (fun i => maskedCandidate g N (trials i)))))))) := by
  apply congrArg μ.prob
  funext trials
  rw [batchStoppedOutput_eq, ← batchMachineOutput_eq, batchMachineOutput_original]

end NuSeal.FinalSourceMatrixTM2
