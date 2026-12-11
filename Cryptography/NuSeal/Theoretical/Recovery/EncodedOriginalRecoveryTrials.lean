import Theoretical.Recovery.EncodedOriginalRecoverySource
import Theoretical.Recovery.EncodedOriginalRecoveryIsolation

set_option backward.isDefEq.respectTransparency false

/-! Independent complete trials arise from actual static unrolling: one full
fair isolation/menu/mask tape, exact source serialization and source iO, fresh
original public generation and one actual witness extraction in every trial. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryTrials
open EncodedOracleDAG FiniteRealLaw EncodedOriginalPayload
open EncodedOriginalQuantumPrograms

abbrev Bits := EncodedOracleDAG.Bits
variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

abbrev matrixWidth (N : Nat) := N^2 * N^2

def matrixBits (a : SourcePaddingCircuit.originalInstance N) : Bits (matrixWidth N) :=
  fun ji => a (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2

abbrev inputWidth := SourceProgramSerialization.compactSourceDataLength (N^2) (N^2)
  (SourcePaddingCircuit.originalLength N hN)
abbrev outputWidth := inputWidth hN +
  (originalPublicWidth g N keyWidth+ConcreteKEExtraction.L g N)

def fairSignature := EncodedExtractionController.hSignature 0
  (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))

def signature := sumSignature (fairSignature hN)
  (EncodedOriginalRecoverySource.signature (r := r) (k := k) (fg := fg)
    (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
    (dWidth := dWidth) hN g)

/-- Retaining ordinary source input and actual output adds only static wiring. -/
def circuit {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (a0 : ℚ) (ha : 0<a0) :
    Circuit (signature (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g)
      (matrixWidth N) (outputWidth (keyWidth := keyWidth) hN g) :=
  (((Circuit.oracle (σ := fairSignature hN) ()).inl
    (EncodedOriginalRecoverySource.signature (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) hN g)).relabel Fin.elim0).keepInput.comp
    ((EncodedOriginalRecoverySource.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha).keepInput.inr
        (fairSignature hN))

def implementation (source : EncodedOriginalRecoverySource.SourcePrimitive hN (s := s)) :=
  QuantumOracleBackend.sumImplementation
    (fun _ : (fairSignature hN).Op => QuantumOracleBackend.fairBits
      (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN)))
    (EncodedOriginalRecoverySource.implementation hN g p source)

abbrev Trial := FiniteMain.Trial hN g
  (Extra := InnerMatrixScheme.Generated.Extra g N) (Key := Bits keyWidth)

noncomputable local instance extraFintype : Fintype (InnerMatrixScheme.Generated.Extra g N) := inferInstance

def encodeTrial (a : SourcePaddingCircuit.originalInstance N)
    (trial : Trial (keyWidth := keyWidth) hN g) : Bits (outputWidth (keyWidth := keyWidth) hN g) :=
  Fin.append (SourceProgramSerialization.compactSourceDataBits a trial.1 trial.2.1)
    (EncodedOriginalRecoverySource.encodeOutput hN g trial.2.2)

def law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (source : EncodedOriginalRecoverySource.SourcePrimitive hN (s := s))
    (hcorrect : p.outer.Correct) (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) (a : SourcePaddingCircuit.originalInstance N) :
    FiniteRealLaw (Trial (keyWidth := keyWidth) hN g) :=
  (isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint (fun hash =>
    (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
      ((EncodedOriginalRecoverySource.algorithms hN g p source hcorrect imageOT).machineSourceLaw
        a0 ha a hash))

/-- No branch is conditioned away: this is the full original finite-main trial. -/
theorem circuit_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (source : EncodedOriginalRecoverySource.SourcePrimitive hN (s := s))
    (hcorrect : p.outer.Correct) (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) (a : SourcePaddingCircuit.originalInstance N) :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) hN g imageOT a0 ha).eval
        (QuantumOracleBackend.semantics (implementation hN g p source)) (matrixBits a) =
    (law hN g p source hcorrect imageOT a0 ha a).map (encodeTrial hN g a) := by
  simp only [circuit, Circuit.eval_comp, Circuit.eval_keepInput, Circuit.eval_relabel,
    implementation, QuantumOracleBackend.semantics_sumImplementation,
    Circuit.eval_inl, Circuit.eval_inr, leftSemantics_sum, rightSemantics_sum,
    Circuit.eval_oracle]
  have hfair (x : Bits 0) : QuantumOracleBackend.semantics
      (fun _ : (fairSignature hN).Op => QuantumOracleBackend.fairBits
        (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN)))
        () x = uniform (Bits (EncodedOriginalRecoveryIsolation.tapeWidth
          (SourcePaddingCircuit.originalLength N hN))) :=
    QuantumOracleBackend.fairBits_law _ x
  rw [hfair]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind, expect_map]
  have hi (bits : Bits (EncodedOriginalRecoveryIsolation.tapeWidth
      (SourcePaddingCircuit.originalLength N hN))) :
      Fin.append (matrixBits a) bits = SourceProgramSerialization.compactSourceDataBits a
        (EncodedOriginalRecoveryIsolation.decodeTape (SourcePaddingCircuit.originalLength N hN) bits).1
        (EncodedOriginalRecoveryIsolation.decodeTape (SourcePaddingCircuit.originalLength N hN) bits).2 :=
    EncodedOriginalRecoveryIsolation.append_sourceMatrix_rawTape a bits
  simp_rw [hi, EncodedOriginalRecoverySource.circuit_law
    hN g p source hcorrect imageOT a0 ha, expect_map]
  have h := congrArg (fun μ => μ.expect (fun sample =>
      ((EncodedOriginalRecoverySource.algorithms hN g p source hcorrect imageOT).machineSourceLaw
        a0 ha a sample.1 sample.2).expect (fun out => test
          (encodeTrial hN g a (sample.1,sample.2,out)))))
    (EncodedOriginalRecoveryIsolation.tape_uniform (SourcePaddingCircuit.originalLength N hN))
  simp only [expect_map, expect_joint, law, encodeTrial] at h ⊢
  exact h

/-- Each slot executes the entire circuit afresh, not merely its last query. -/
def bundleCircuit {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (a0 : ℚ) (ha : 0<a0) (R : Nat) :=
  Circuit.bundleCount (fun _ : Fin R => circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
    (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha)

/-- The full independent law follows from the actual static circuit unrolling. -/
theorem bundleCircuit_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (source : EncodedOriginalRecoverySource.SourcePrimitive hN (s := s))
    (hcorrect : p.outer.Correct) (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) (R : Nat) (a : SourcePaddingCircuit.originalInstance N) :
    (bundleCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) hN g imageOT a0 ha R).eval
        (QuantumOracleBackend.semantics (implementation hN g p source)) (matrixBits a) =
    ((law hN g p source hcorrect imageOT a0 ha a).iid R).map
      (fun trials => Circuit.flattenBundle (fun i => encodeTrial hN g a (trials i))) := by
  rw [bundleCircuit, Circuit.eval_bundleCount]
  simp_rw [circuit_law hN g p source hcorrect imageOT a0 ha a]
  rw [← independent_map (fun _ : Fin R => law hN g p source hcorrect imageOT a0 ha a)
    (fun _ => encodeTrial hN g a), law_map_map]
  rfl

end NuSeal.EncodedOriginalRecoveryTrials

#print axioms NuSeal.EncodedOriginalRecoveryTrials.Bits

#print axioms NuSeal.EncodedOriginalRecoveryTrials.matrixWidth

#print axioms NuSeal.EncodedOriginalRecoveryTrials.matrixBits

#print axioms NuSeal.EncodedOriginalRecoveryTrials.inputWidth

#print axioms NuSeal.EncodedOriginalRecoveryTrials.outputWidth

#print axioms NuSeal.EncodedOriginalRecoveryTrials.fairSignature

#print axioms NuSeal.EncodedOriginalRecoveryTrials.signature

#print axioms NuSeal.EncodedOriginalRecoveryTrials.circuit

#print axioms NuSeal.EncodedOriginalRecoveryTrials.implementation

#print axioms NuSeal.EncodedOriginalRecoveryTrials.Trial

#print axioms NuSeal.EncodedOriginalRecoveryTrials.encodeTrial

#print axioms NuSeal.EncodedOriginalRecoveryTrials.law

#print axioms NuSeal.EncodedOriginalRecoveryTrials.circuit_law

#print axioms NuSeal.EncodedOriginalRecoveryTrials.bundleCircuit

#print axioms NuSeal.EncodedOriginalRecoveryTrials.bundleCircuit_law
