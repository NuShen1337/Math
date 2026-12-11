import Theoretical.Recovery.FinalRecoveryCircuitResources

/-! # Paid framing bounds for ordinary-input NAND source recovery

These expressions charge the complete framed program, header, callback tables,
and clock. Their parameters are only input/output dimensions and a gate bound.
-/
set_option maxHeartbeats 500000
noncomputable section
namespace NuSeal.FinalSourceMatrixTM2
open Compiler NandArithmetic Turing

/-- Literal program and input-header bound for a fixed NAND graph. -/
def literalSizeBound (I O G : Nat) : Nat :=
  I + G * (2 * (I + G) + 3) + O * (I + G + 2) + 3

/-- Paid framed-run clock, including writes before evaluation. -/
def timeBound (I O G : Nat) : Nat :=
  24 * (I + literalSizeBound I O G) ^ 2

/-- Full serialized control, including finite callback tables. -/
def fullControlBound (I O G : Nat) : Nat :=
  434 * (literalSizeBound I O G + 30) ^ 2

theorem literalSize_le {I O G : Nat} (c : Circuit I O) (hG : c.gates ≤ G) :
    NandTM2Framing.literalSize c ≤ literalSizeBound I O G := by
  refine (NandTM2Framing.literalSize_le c).trans ?_
  unfold literalSizeBound
  gcongr

theorem circuit_resources {I O G : Nat} (c : Circuit I O) (hG : c.gates ≤ G) :
    c.gates ≤ G ∧
      NandTM2Framing.literalSize c ≤ literalSizeBound I O G ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ fullControlBound I O G ∧
      NandTM2Framing.totalClock c ≤ timeBound I O G := by
  refine ⟨hG, literalSize_le c hG, ?_, ?_⟩
  · refine (ConcreteFramedVerifierTM2.controlBits_bound c).trans ?_
    unfold fullControlBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (literalSize_le c hG) _) 2)
  · have ht := NandTM2Framing.totalClock_le c (fun _ => false)
    simp only [List.length_ofFn] at ht
    refine ht.trans ?_
    unfold timeBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left (literalSize_le c hG) _) 2)

/-- Literal observation of the stopped TM2 output stack. -/
def circuitStoppedOutput {I O : Nat} (c : Circuit I O) (x : Fin I → Bool) :
    Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header I)
    (NandTM2Framing.suffix c) (NandTM2Framing.totalClock c)
    (initList (NandTM2Framing.circuitMachine c) (List.ofFn x))).map
      (fun st => st.stk .output)

theorem circuitStoppedOutput_eq {I O : Nat} (c : Circuit I O) (x : Fin I → Bool) :
    circuitStoppedOutput c x = some (List.ofFn (c.eval x)) := by
  dsimp only [circuitStoppedOutput]
  rw [NandTM2Framing.circuit_run]
  rfl

/-- Vector decoding of the real stopped stack; its default is unreachable. -/
def circuitMachineOutput {I O : Nat} (c : Circuit I O) (x : Fin I → Bool) :
    Fin O → Bool :=
  ((circuitStoppedOutput c x).bind (NandTM2.vectorDecode O)).getD (fun _ => false)

theorem circuitMachineOutput_eq {I O : Nat} (c : Circuit I O) (x : Fin I → Bool) :
    circuitMachineOutput c x = c.eval x := by
  unfold circuitMachineOutput
  rw [circuitStoppedOutput_eq]
  change (NandTM2.vectorDecode O (List.ofFn (c.eval x))).getD (fun _ => false) = _
  rw [NandTM2.vectorDecode_ofFn]
  rfl

/-- Every unrestricted ordinary input halts within the same dimension-only bound. -/
def circuitOutputsInTime {I O G : Nat} (c : Circuit I O) (hG : c.gates ≤ G)
    (x : Fin I → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine c) (List.ofFn x)
      (some (List.ofFn (circuitMachineOutput c x))) (timeBound I O G) where
  steps := NandTM2Framing.totalClock c
  evals_in_steps := by rw [circuitMachineOutput_eq]; exact NandTM2Framing.circuit_run c x
  steps_le_m := (circuit_resources c hG).2.2.2

end NuSeal.FinalSourceMatrixTM2
