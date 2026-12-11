import Theoretical.Transfer.Classical.EncodedClassicalOriginalPrograms
import Theoretical.Recovery.EncodedOriginalRecoveryComplete

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The same complete source-recovery DAG, including runtime source assembly,
all independent trials and the final checked first-success NAND selector,
compiled to an actual classical fair-tape program. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedClassicalOriginalRecoveryComplete
open EncodedOracleDAG FiniteRealLaw ClassicalOracleBackend
open EncodedClassicalOriginalPrimitives EncodedClassicalOriginalPrograms

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
  (source : ClassicalOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)

noncomputable local instance extraFintype : Fintype (InnerMatrixScheme.Generated.Extra g N) := inferInstance

def sourceImplementation : Implementation
    (EncodedOriginalRecoverySource.signature (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) hN g) :=
  sumImplementation (fun _ => source) (sumImplementation p.sourceImplementation p.implementation)

def implementation : Implementation
    (EncodedOriginalRecoveryTrials.signature (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) hN g) :=
  sumImplementation
    (fun _ : (EncodedOriginalRecoveryTrials.fairSignature hN).Op =>
      fairBits (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN)))
    (sourceImplementation hN g p source)

theorem implementation_law_eq (hcorrect : p.outer.Correct) :
    semantics (implementation hN g p source) =
      QuantumOracleBackend.semantics (EncodedOriginalRecoveryTrials.implementation hN g p.toQuantum
        (QuantumOracleBackend.fromClassical source)) := by
  funext op x
  rcases op with (op | op)
  · exact (fairBits_law _ x).trans (QuantumOracleBackend.fairBits_law _ x).symm
  · rcases op with (op | op)
    · exact (QuantumOracleBackend.fromClassical_law source x).symm
    · rcases op with (op | op)
      · exact congrFun (congrFun (p.sourceImplementation_law_eq hcorrect) op) x
      · exact congrFun (congrFun p.implementation_law_eq op) x

def compile {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (a0 : ℚ) (ha : 0<a0) (R : Nat) :
    ClassicalOracleBackend.Primitive (EncodedOriginalRecoveryTrials.matrixWidth N)
      (SourcePaddingCircuit.originalLength N hN+1) :=
  ClassicalOracleBackend.compiledPrimitive (implementation hN g p source)
    (EncodedOriginalRecoveryComplete.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha R)

theorem compile_law_eq {ImageST ImageResponse : Type*}
    (hcorrect : p.outer.Correct) (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) (R : Nat) (x : Bits (EncodedOriginalRecoveryTrials.matrixWidth N)) :
    (compile hN g p source imageOT a0 ha R).law x =
      (EncodedOriginalRecoveryComplete.compile hN g p.toQuantum
        (QuantumOracleBackend.fromClassical source) imageOT a0 ha R).law x := by
  rw [compile, compiledPrimitive_law, implementation_law_eq _ _ _ _ hcorrect,
    EncodedOriginalRecoveryComplete.compile, QuantumOracleBackend.flatCompile_law]

/-- Every emitted-answer event agrees with the unchanged semantic IID trial
law, including failure. No test accepts a conditioned or resampled source. -/
theorem compile_returned_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (hcorrect : p.outer.Correct) (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) (R : Nat) (a : SourcePaddingCircuit.originalInstance N)
    (event : Option (Fin (N^2) → Fin 256 → Int) → Prop) :
    ((compile hN g p source imageOT a0 ha R).law
      (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => event (EncodedOriginalRecoveryComplete.readAnswer hN packet)) =
      ((EncodedOriginalRecoveryTrials.law hN g p.toQuantum
        (QuantumOracleBackend.fromClassical source) hcorrect imageOT a0 ha a).iid R).prob
          (fun trials => event (FinalSourceMatrixTM2.returnedOriginal hN g a trials)) := by
  rw [compile_law_eq _ _ _ _ hcorrect]
  exact EncodedOriginalRecoveryComplete.compile_returned_law hN g p.toQuantum
    (QuantumOracleBackend.fromClassical source) hcorrect imageOT a0 ha R a event

end NuSeal.EncodedClassicalOriginalRecoveryComplete

#print axioms NuSeal.EncodedClassicalOriginalRecoveryComplete.sourceImplementation
#print axioms NuSeal.EncodedClassicalOriginalRecoveryComplete.implementation
#print axioms NuSeal.EncodedClassicalOriginalRecoveryComplete.implementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalRecoveryComplete.compile
#print axioms NuSeal.EncodedClassicalOriginalRecoveryComplete.compile_law_eq
#print axioms NuSeal.EncodedClassicalOriginalRecoveryComplete.compile_returned_law

#print axioms NuSeal.EncodedClassicalOriginalRecoveryComplete.extraFintype
