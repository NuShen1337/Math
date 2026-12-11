import Theoretical.Circuits.FinalSourceMatrixTM2Batch
import Theoretical.Recovery.FinalRecoveryTM2Output

/-! # Raw-matrix stopped output is the original finite-main returned answer

No serialized source checker is an input. The actual machine emits sign and
magnitude bits and a presence flag computed by extraction, XOR, the raw-matrix
NAND checker and first-verified mux selection. Reading those emitted bits gives
exactly the existing finite-main source result, pointwise on every trial list.
-/
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.FinalSourceMatrixTM2
open Compiler FinalRecoveryCircuit SourceEncoding SourceCircuitSemantics FiniteRealLaw
attribute [local irreducible] batchCircuit FinalSourceMatrixCircuit.recoveryCircuit batchMachineOutput

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {Extra Key : Type*}

/-- Standard decoding observes only the literal machine's final output packet. -/
def returnedOriginal {R : Nat} (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key)) :
    Option (Fin (N ^ 2) → Fin 256 → Int) :=
  (packetDecode (batchMachineOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N
    (generatedSourceParameters N hN).scale R
    (batchInput (fun i => trialInput hN g source
      (FinalRecoveryTM2.projectedTrial hN g (trials i))) false))).map
        (FinalRecoveryTM2.readOriginal hN)

/-- Exact equality, without acceptance, isolation, independence or canonicality. -/
theorem returnedOriginal_eq {R : Nat} (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key)) :
    returnedOriginal hN g source trials = FiniteMain.sourceResult hN g source trials := by
  unfold returnedOriginal
  rw [batchMachineOutput_original, packetDecode_optionPacket]
  change (VerifiedSearch.first (FiniteMain.verifyAnswer hN source ∘ FinalRecoveryTM2.readOriginal hN)
    (List.ofFn (fun i => maskedCandidate g N
      (FinalRecoveryTM2.projectedTrial hN g (trials i))))).map _ = _
  rw [← FinalRecoveryTM2.first_map, List.map_ofFn]
  simp only [Function.comp_def, FinalRecoveryTM2.readOriginal_projected]
  rfl

/-- A returned witness satisfies the original checked source relation. -/
theorem returnedOriginal_sound {R : Nat} (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key))
    (w : Fin (N ^ 2) → Fin 256 → Int) (hw : returnedOriginal hN g source trials = some w) :
    FiniteMain.verifyAnswer hN source w = true := by
  rw [returnedOriginal_eq] at hw
  exact FiniteMain.sourceResult_sound hN g source trials w hw

/-- Any finite-main success law transfers to the paid raw-matrix execution. -/
theorem returnedOriginal_probability [Fintype Extra] [Fintype Key] {R : Nat}
    (law : FiniteRealLaw (Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key)))
    (source : SourcePaddingCircuit.originalInstance N) :
    law.prob (fun trials => (returnedOriginal hN g source trials).isSome = true) =
      law.prob (fun trials => ∃ i,
        FiniteMain.verifyAnswer hN source (FiniteMain.decodeTrial hN g (trials i)) = true) := by
  simpa only [returnedOriginal_eq] using FiniteMain.sourceResult_probability hN g law source

/-- All events of the returned original witness have the finite-main law. -/
theorem returnedOriginal_jointLaw [Fintype Extra] [Fintype Key] {R : Nat}
    (law : FiniteRealLaw (Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key)))
    (source : SourcePaddingCircuit.originalInstance N)
    (event : Option (Fin (N ^ 2) → Fin 256 → Int) → Prop) :
    law.prob (fun trials => event (returnedOriginal hN g source trials)) =
      law.prob (fun trials => event (FiniteMain.sourceResult hN g source trials)) := by
  simp only [returnedOriginal_eq]

end NuSeal.FinalSourceMatrixTM2
