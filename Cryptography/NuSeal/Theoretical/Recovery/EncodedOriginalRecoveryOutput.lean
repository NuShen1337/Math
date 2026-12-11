import Theoretical.Encryption.Encoded.EncodedOriginalPayloadPublic
import Theoretical.Source.SourceProgramSerializationSourceInput
import Theoretical.Circuits.FinalSourceMatrixTM2Output

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Explicit dynamic-input wiring from each retained original trial to the
raw-matrix first-checked recovery circuit. The source matrix is ordinary input
and the only added constant is synthesized by three charged NAND gates. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryOutput
open NandArithmetic EncodedOriginalPayload InnerMatrixScheme
open FinalRecoveryCircuit
open scoped BigOperators

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  (keyWidth : Nat)

abbrev Trial := FiniteMain.Trial hN g (Extra := Generated.Extra g N) (Key := Bits keyWidth)

def sourceWidth : Nat := SourceProgramSerialization.compactSourceDataLength
  (N^2) (N^2) (SourcePaddingCircuit.originalLength N hN)

def trialWidth : Nat := sourceWidth hN +
  (originalPublicWidth g N keyWidth + CompiledPublicData.length g N)

/-- All source random data, code, public compiler tape, M key, outer keys and
extracted witness remain in this word, even though the checker needs a subset. -/
def encodeTrial (source : SourcePaddingCircuit.originalInstance N)
    (trial : Trial hN g keyWidth) : Bits (trialWidth hN g keyWidth) :=
  Fin.append (SourceProgramSerialization.compactSourceDataBits source trial.1 trial.2.1)
    (Fin.append (encodeOriginalPublic g N keyWidth
      ((trial.2.2.1, trial.2.2.2.1), trial.2.2.2.2.1)) trial.2.2.2.2.2)

def sourceSlot (i : Fin (sourceWidth hN)) : Fin (trialWidth hN g keyWidth) :=
  i.castAdd _

def publicSlot (i : Fin (originalPublicWidth g N keyWidth)) :
    Fin (trialWidth hN g keyWidth) :=
  (i.castAdd (CompiledPublicData.length g N)).natAdd (sourceWidth hN)

def tapeSlot (i : Fin (CompiledPublicData.tapeLength g N)) :
    Fin (trialWidth hN g keyWidth) :=
  publicSlot hN g keyWidth ((i.castAdd
    (publicWidth (Generated.config g N) + CompiledPublicData.length g N * keyWidth)).natAdd s)

def witnessSlot (i : Fin (CompiledPublicData.length g N)) :
    Fin (trialWidth hN g keyWidth) :=
  (i.natAdd (originalPublicWidth g N keyWidth)).natAdd (sourceWidth hN)

def maskSlot (i : Fin (SourcePaddingCircuit.originalLength N hN)) :
    Fin (trialWidth hN g keyWidth) :=
  sourceSlot hN g keyWidth (SourceProgramSerialization.compactSourceMaskSlot _ _ _ i)

def matrixSlot (i : Fin ((N^2)*(N^2))) : Fin (trialWidth hN g keyWidth) :=
  sourceSlot hN g keyWidth (SourceProgramSerialization.compactSourceMatrixSlot _ _ _ i)

/-- Last input is the synthesized zero; all other outputs are literal selectors. -/
def trialWire : Fin (FinalSourceMatrixCircuit.recoveryInputLength g N (N^2) (N^2)) →
    Fin (trialWidth hN g keyWidth + 1) :=
  Fin.append
    (Fin.append (fun i => (tapeSlot hN g keyWidth i).castSucc)
      (fun i => (witnessSlot hN g keyWidth i).castSucc))
    (Fin.append (fun i => (maskSlot hN g keyWidth i).castSucc)
      (Fin.append (fun i => (matrixSlot hN g keyWidth i).castSucc)
        (fun _ : Fin 1 => (0 : Fin 1).natAdd (trialWidth hN g keyWidth))))

/-- Three NAND gates create zero from an arbitrary input bit. -/
def zeroCircuit {n : Nat} (seed : Fin n) : Circuit n 1 :=
  (KESelectorCircuit.constants seed).mapOutput (fun _ => 0)

@[simp] theorem zeroCircuit_eval {n : Nat} (seed : Fin n) (x : Bits n) :
    (zeroCircuit seed).eval x = fun _ => false := by
  simp [zeroCircuit, Function.comp_def]

@[simp] theorem zeroCircuit_gates {n : Nat} (seed : Fin n) :
    (zeroCircuit seed).gates = 3 := by simp [zeroCircuit]

def trialCircuit : Circuit (trialWidth hN g keyWidth)
    (FinalSourceMatrixCircuit.recoveryInputLength g N (N^2) (N^2)) :=
  ((Circuit.select id).fanout (zeroCircuit (sourceSlot hN g keyWidth
    (SourceProgramSerialization.compactSourceDataSeed _ _ _)))).comp
      (Circuit.select (trialWire hN g keyWidth))

@[simp] theorem trialCircuit_gates : (trialCircuit hN g keyWidth).gates = 3 := by
  simp [trialCircuit]

theorem trialWire_eval (source : SourcePaddingCircuit.originalInstance N)
    (trial : Trial hN g keyWidth) :
    Fin.append (encodeTrial hN g keyWidth source trial) (fun _ : Fin 1 => false) ∘
      trialWire hN g keyWidth =
    FinalSourceMatrixTM2.trialInput hN g source (FinalRecoveryTM2.projectedTrial hN g trial) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [Fin.castSucc, trialWire, encodeTrial, tapeSlot, publicSlot, witnessSlot,
        encodeOriginalPublic, FinalSourceMatrixTM2.trialInput,
        FinalRecoveryTM2.projectedTrial, FinalSourceMatrixCircuit.recoveryInput,
        FinalRecoveryCircuit.inputBits]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [Fin.castSucc, trialWire, encodeTrial, maskSlot, sourceSlot,
        SourceProgramSerialization.compactSourceMaskSlot,
        SourceProgramSerialization.compactSourceDataBits,
        FinalSourceMatrixTM2.trialInput, FinalRecoveryTM2.projectedTrial,
        FinalSourceMatrixCircuit.recoveryInput, FinalRecoveryCircuit.inputBits]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp [Fin.castSucc, trialWire, encodeTrial, matrixSlot, sourceSlot,
          SourceProgramSerialization.compactSourceMatrixSlot,
          SourceProgramSerialization.compactSourceDataBits,
          FinalSourceMatrixTM2.trialInput, FinalRecoveryTM2.projectedTrial,
          FinalSourceMatrixCircuit.recoveryInput, FinalRecoveryCircuit.inputBits,
          FinalSourceMatrixCircuit.matrixBits, SourcePaddingCircuit.matrix]
      · simp [Fin.castSucc, trialWire, FinalSourceMatrixTM2.trialInput,
          FinalRecoveryTM2.projectedTrial, FinalSourceMatrixCircuit.recoveryInput,
          FinalRecoveryCircuit.inputBits]

theorem trialCircuit_eval (source : SourcePaddingCircuit.originalInstance N)
    (trial : Trial hN g keyWidth) :
    (trialCircuit hN g keyWidth).eval (encodeTrial hN g keyWidth source trial) =
      FinalSourceMatrixTM2.trialInput hN g source (FinalRecoveryTM2.projectedTrial hN g trial) := by
  simp only [trialCircuit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, zeroCircuit_eval]
  exact trialWire_eval hN g keyWidth source trial

/-- Each block uses the same selector; the last supplied bit is only a seed. -/
def batchWire (R : Nat) :
    Fin (batchInputLength R (FinalSourceMatrixCircuit.recoveryInputLength g N (N^2) (N^2))) →
    Fin (batchInputLength R (trialWidth hN g keyWidth) + 1) :=
  Fin.append (fun q =>
    Fin.addCases
      (fun k => (blockSlot (finProdFinEquiv.symm q).1 k).castSucc)
      (fun _ : Fin 1 => (0 : Fin 1).natAdd (batchInputLength R (trialWidth hN g keyWidth)))
      (trialWire hN g keyWidth (finProdFinEquiv.symm q).2))
    (fun _ : Fin 1 => (0 : Fin 1).natAdd (batchInputLength R (trialWidth hN g keyWidth)))

/-- One shared three-gate zero suffices for all blocks and the batch seed. -/
def batchAdapter (R : Nat) : Circuit (batchInputLength R (trialWidth hN g keyWidth))
    (batchInputLength R (FinalSourceMatrixCircuit.recoveryInputLength g N (N^2) (N^2))) :=
  ((Circuit.select id).fanout (zeroCircuit (Fin.last _))).comp
    (Circuit.select (batchWire hN g keyWidth R))

@[simp] theorem batchAdapter_gates (R : Nat) :
    (batchAdapter hN g keyWidth R).gates = 3 := by simp [batchAdapter]

theorem batchWire_block {R : Nat} (xs : Fin R → Bits (trialWidth hN g keyWidth))
    (seed : Bool) (i : Fin R) (q : Fin (trialWidth hN g keyWidth + 1)) :
    Fin.append (batchInput xs seed) (fun _ : Fin 1 => false)
      (Fin.addCases (fun k => (blockSlot i k).castSucc)
        (fun _ : Fin 1 => (0 : Fin 1).natAdd (batchInputLength R (trialWidth hN g keyWidth))) q) =
      Fin.append (xs i) (fun _ : Fin 1 => false) q := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) q
  · simp only [Fin.addCases_left, Fin.castSucc, Fin.append_left]
    exact congrFun (batchInput_block xs seed i) k
  · simp

theorem batchAdapter_eval {R : Nat} (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → Trial hN g keyWidth) (seed : Bool) :
    (batchAdapter hN g keyWidth R).eval
      (batchInput (fun i => encodeTrial hN g keyWidth source (trials i)) seed) =
      batchInput (fun i => FinalSourceMatrixTM2.trialInput hN g source
        (FinalRecoveryTM2.projectedTrial hN g (trials i))) false := by
  simp only [batchAdapter, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, zeroCircuit_eval]
  funext q
  refine Fin.addCases (fun j => ?_) (fun j => ?_) q
  · simp only [Function.comp_apply, batchWire, Fin.append_left]
    rw [batchWire_block]
    simpa only [batchInput, Fin.append_left, Function.comp_apply] using
      congrFun (trialWire_eval hN g keyWidth source (trials (finProdFinEquiv.symm j).1))
        (finProdFinEquiv.symm j).2
  · simp [batchWire, batchInput]

/-- A single real NAND DAG: dynamic trial wiring, recovery, raw-matrix checking,
and first-verified selection. No source data is fixed into its syntax. -/
def checkedCircuit (R : Nat) : Circuit (batchInputLength R (trialWidth hN g keyWidth))
    (SourcePaddingCircuit.originalLength N hN + 1) :=
  (batchAdapter hN g keyWidth R).comp
    (FinalSourceMatrixTM2.batchCircuit (r := N^2) (d := 256) (t := N^2) g N
      (generatedSourceParameters N hN).scale R)

theorem checkedCircuit_eval {R : Nat} (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → Trial hN g keyWidth) (seed : Bool) :
    (checkedCircuit hN g keyWidth R).eval
      (batchInput (fun i => encodeTrial hN g keyWidth source (trials i)) seed) =
      FinalSourceMatrixTM2.batchMachineOutput (r := N^2) (d := 256) (t := N^2) g N
        (generatedSourceParameters N hN).scale R
        (batchInput (fun i => FinalSourceMatrixTM2.trialInput hN g source
          (FinalRecoveryTM2.projectedTrial hN g (trials i))) false) := by
  rw [checkedCircuit, Circuit.eval_comp, batchAdapter_eval,
    FinalSourceMatrixTM2.batchMachineOutput_eq]

/-- Exact pointwise original output, including arbitrary malformed witnesses,
correlated trials, zero repetitions and either value of the supplied seed. -/
theorem checkedCircuit_returnedOriginal {R : Nat}
    (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → Trial hN g keyWidth) (seed : Bool) :
    (packetDecode ((checkedCircuit hN g keyWidth R).eval
      (batchInput (fun i => encodeTrial hN g keyWidth source (trials i)) seed))).map
        (FinalRecoveryTM2.readOriginal hN) =
      FinalSourceMatrixTM2.returnedOriginal hN g source trials := by
  rw [checkedCircuit_eval]
  rfl

@[simp] theorem checkedCircuit_gates (R : Nat) :
    (checkedCircuit hN g keyWidth R).gates =
      3 + (R * ((FinalSourceMatrixCircuit.recoveryCircuit
        (r := N^2) (d := 256) (t := N^2) g N
        (generatedSourceParameters N hN).scale).gates +
        8 * (SourcePaddingCircuit.originalLength N hN + 1)) + 3) := by
  simp only [checkedCircuit, Circuit.gates_comp, batchAdapter_gates,
    FinalSourceMatrixTM2.batchCircuit_gates]
  rfl

/-- This observation is taken from the actual framed TM2 stopped output. -/
def machineOutput (R : Nat) (x : Bits (batchInputLength R (trialWidth hN g keyWidth))) :
    Packet (SourcePaddingCircuit.originalLength N hN) :=
  FinalSourceMatrixTM2.circuitMachineOutput (checkedCircuit hN g keyWidth R) x

theorem machineOutput_returnedOriginal {R : Nat}
    (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → Trial hN g keyWidth) (seed : Bool) :
    (packetDecode (machineOutput hN g keyWidth R
      (batchInput (fun i => encodeTrial hN g keyWidth source (trials i)) seed))).map
        (FinalRecoveryTM2.readOriginal hN) =
      FinalSourceMatrixTM2.returnedOriginal hN g source trials := by
  rw [machineOutput, FinalSourceMatrixTM2.circuitMachineOutput_eq]
  exact checkedCircuit_returnedOriginal hN g keyWidth source trials seed

/-- A dimension-only bound for the complete adapter and checked batch. -/
def checkedGateBound (R : Nat) : Nat :=
  3 + FinalSourceMatrixTM2.batchGateBound (CompilerSignedPayload.compiledInputLength g N)
    (N^2) 256 (N^2) (generatedSourceParameters N hN).radius R

theorem checkedCircuit_gates_le (R : Nat) :
    (checkedCircuit hN g keyWidth R).gates ≤ checkedGateBound hN g R := by
  unfold checkedCircuit checkedGateBound
  rw [Circuit.gates_comp, batchAdapter_gates]
  exact Nat.add_le_add_left (FinalSourceMatrixTM2.batch_gates_le g N
    (generatedSourceParameters N hN).scale R) 3

/-- Charges the full input, literal graph, finite-control tables and run clock. -/
theorem checkedCircuit_resources (R : Nat) :
    let I := batchInputLength R (trialWidth hN g keyWidth)
    let O := SourcePaddingCircuit.originalLength N hN + 1
    let G := checkedGateBound hN g R
    let c := checkedCircuit hN g keyWidth R
    c.gates ≤ G ∧
      NandTM2Framing.literalSize c ≤ FinalSourceMatrixTM2.literalSizeBound I O G ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ FinalSourceMatrixTM2.fullControlBound I O G ∧
      NandTM2Framing.totalClock c ≤ FinalSourceMatrixTM2.timeBound I O G :=
  FinalSourceMatrixTM2.circuit_resources (checkedCircuit hN g keyWidth R)
    (checkedCircuit_gates_le hN g keyWidth R)

/-- Every ordinary input executes in one explicit paid framed-machine clock. -/
def outputsInTime (R : Nat) (x : Bits (batchInputLength R (trialWidth hN g keyWidth))) :
    Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (checkedCircuit hN g keyWidth R))
      (List.ofFn x) (some (List.ofFn (machineOutput hN g keyWidth R x)))
      (FinalSourceMatrixTM2.timeBound (batchInputLength R (trialWidth hN g keyWidth))
        (SourcePaddingCircuit.originalLength N hN + 1) (checkedGateBound hN g R)) :=
  FinalSourceMatrixTM2.circuitOutputsInTime (checkedCircuit hN g keyWidth R)
    (checkedCircuit_gates_le hN g keyWidth R) x

end NuSeal.EncodedOriginalRecoveryOutput

/-! Local declaration audit for this independent integration module. -/
#print axioms NuSeal.EncodedOriginalRecoveryOutput.Trial
#print axioms NuSeal.EncodedOriginalRecoveryOutput.sourceWidth
#print axioms NuSeal.EncodedOriginalRecoveryOutput.trialWidth
#print axioms NuSeal.EncodedOriginalRecoveryOutput.encodeTrial
#print axioms NuSeal.EncodedOriginalRecoveryOutput.sourceSlot
#print axioms NuSeal.EncodedOriginalRecoveryOutput.publicSlot
#print axioms NuSeal.EncodedOriginalRecoveryOutput.tapeSlot
#print axioms NuSeal.EncodedOriginalRecoveryOutput.witnessSlot
#print axioms NuSeal.EncodedOriginalRecoveryOutput.maskSlot
#print axioms NuSeal.EncodedOriginalRecoveryOutput.matrixSlot
#print axioms NuSeal.EncodedOriginalRecoveryOutput.trialWire
#print axioms NuSeal.EncodedOriginalRecoveryOutput.zeroCircuit
#print axioms NuSeal.EncodedOriginalRecoveryOutput.zeroCircuit_eval
#print axioms NuSeal.EncodedOriginalRecoveryOutput.zeroCircuit_gates
#print axioms NuSeal.EncodedOriginalRecoveryOutput.trialCircuit
#print axioms NuSeal.EncodedOriginalRecoveryOutput.trialCircuit_gates
#print axioms NuSeal.EncodedOriginalRecoveryOutput.trialWire_eval
#print axioms NuSeal.EncodedOriginalRecoveryOutput.trialCircuit_eval
#print axioms NuSeal.EncodedOriginalRecoveryOutput.batchWire
#print axioms NuSeal.EncodedOriginalRecoveryOutput.batchAdapter
#print axioms NuSeal.EncodedOriginalRecoveryOutput.batchAdapter_gates
#print axioms NuSeal.EncodedOriginalRecoveryOutput.batchWire_block
#print axioms NuSeal.EncodedOriginalRecoveryOutput.batchAdapter_eval
#print axioms NuSeal.EncodedOriginalRecoveryOutput.checkedCircuit
#print axioms NuSeal.EncodedOriginalRecoveryOutput.checkedCircuit_eval
#print axioms NuSeal.EncodedOriginalRecoveryOutput.checkedCircuit_returnedOriginal
#print axioms NuSeal.EncodedOriginalRecoveryOutput.checkedCircuit_gates
#print axioms NuSeal.EncodedOriginalRecoveryOutput.machineOutput
#print axioms NuSeal.EncodedOriginalRecoveryOutput.machineOutput_returnedOriginal
#print axioms NuSeal.EncodedOriginalRecoveryOutput.checkedGateBound
#print axioms NuSeal.EncodedOriginalRecoveryOutput.checkedCircuit_gates_le
#print axioms NuSeal.EncodedOriginalRecoveryOutput.checkedCircuit_resources
#print axioms NuSeal.EncodedOriginalRecoveryOutput.outputsInTime
