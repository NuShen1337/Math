import Theoretical.Transfer.Encoded.EncodedOriginalSearchSource
import Theoretical.Recovery.EncodedOriginalRecoveryIsolation

/-! Independent complete trials arise from actual static unrolling: one full
fair isolation/menu/mask tape, exact source serialization and source iO, fresh
original public generation and one direct search execution in every trial. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedOriginalSearchTrials
open EncodedOracleDAG FiniteRealLaw EncodedOriginalPayload

abbrev Bits := EncodedOracleDAG.Bits
variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {outerRT outerST keyWidth responseWidth : Nat}
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (search : EncodedOriginalSearchPublicT.Searcher g N keyWidth)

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
  (EncodedOriginalSearchSource.signature (keyWidth := keyWidth) hN g)

/-- Retaining ordinary source input and actual output adds only static wiring. -/
def circuit :
    Circuit (signature (keyWidth := keyWidth) hN g)
      (matrixWidth N) (outputWidth (keyWidth := keyWidth) hN g) :=
  (((Circuit.oracle (σ := fairSignature hN) ()).inl
    (EncodedOriginalSearchSource.signature (keyWidth := keyWidth) hN g)).relabel Fin.elim0).keepInput.comp
    ((EncodedOriginalSearchSource.circuit (keyWidth := keyWidth) hN g).keepInput.inr
        (fairSignature hN))

def implementation (source : EncodedOriginalSearchSource.SourcePrimitive hN (s := s)) :=
  QuantumOracleBackend.sumImplementation
    (fun _ : (fairSignature hN).Op => QuantumOracleBackend.fairBits
      (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN)))
    (EncodedOriginalSearchSource.implementation hN g ot search source)

abbrev Trial := FiniteMain.Trial hN g
  (Extra := InnerMatrixScheme.Generated.Extra g N) (Key := Bits keyWidth)

noncomputable local instance extraFintype : Fintype (InnerMatrixScheme.Generated.Extra g N) := inferInstance

def encodeTrial (a : SourcePaddingCircuit.originalInstance N)
    (trial : Trial (keyWidth := keyWidth) hN g) : Bits (outputWidth (keyWidth := keyWidth) hN g) :=
  Fin.append (SourceProgramSerialization.compactSourceDataBits a trial.1 trial.2.1)
    (EncodedOriginalSearchSource.encodeOutput hN g trial.2.2)

def law
    (source : EncodedOriginalSearchSource.SourcePrimitive hN (s := s))
    (hcorrect : ot.Correct) (a : SourcePaddingCircuit.originalInstance N) :
    FiniteRealLaw (Trial (keyWidth := keyWidth) hN g) :=
  (isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint (fun hash =>
    (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
      (EncodedOriginalSearchReduction.sourceLaw hN g (EncodedOriginalSearchSource.typedSourceIO hN source)
        (ot.toOT hcorrect).first search.law a hash))

/-- No branch is conditioned away: this is the full original finite-main trial. -/
theorem circuit_law
    (source : EncodedOriginalSearchSource.SourcePrimitive hN (s := s))
    (hcorrect : ot.Correct) (a : SourcePaddingCircuit.originalInstance N) :
    (circuit (keyWidth := keyWidth) hN g).eval
        (QuantumOracleBackend.semantics (implementation hN g ot search source)) (matrixBits a) =
    (law hN g ot search source hcorrect a).map (encodeTrial hN g a) := by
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
  simp_rw [hi, EncodedOriginalSearchSource.circuit_law
    hN g ot search source hcorrect, expect_map]
  have h := congrArg (fun μ => μ.expect (fun sample =>
      (EncodedOriginalSearchReduction.sourceLaw hN g (EncodedOriginalSearchSource.typedSourceIO hN source)
        (ot.toOT hcorrect).first search.law a sample.1 sample.2).expect (fun out => test
          (encodeTrial hN g a (sample.1,sample.2,out)))))
    (EncodedOriginalRecoveryIsolation.tape_uniform (SourcePaddingCircuit.originalLength N hN))
  simp only [expect_map, expect_joint, law, encodeTrial] at h ⊢
  exact h

/-- Each slot executes the entire circuit afresh, not merely its last query. -/
def bundleCircuit (R : Nat) :=
  Circuit.bundleCount (fun _ : Fin R => circuit (keyWidth := keyWidth) hN g)

/-- The full independent law follows from the actual static circuit unrolling. -/
theorem bundleCircuit_law
    (source : EncodedOriginalSearchSource.SourcePrimitive hN (s := s))
    (hcorrect : ot.Correct) (R : Nat) (a : SourcePaddingCircuit.originalInstance N) :
    (bundleCircuit (keyWidth := keyWidth) hN g R).eval
        (QuantumOracleBackend.semantics (implementation hN g ot search source)) (matrixBits a) =
    ((law hN g ot search source hcorrect a).iid R).map
      (fun trials => Circuit.flattenBundle (fun i => encodeTrial hN g a (trials i))) := by
  rw [bundleCircuit, Circuit.eval_bundleCount]
  simp_rw [circuit_law hN g ot search source hcorrect a]
  rw [← independent_map (fun _ : Fin R => law hN g ot search source hcorrect a)
    (fun _ => encodeTrial hN g a), law_map_map]
  rfl

end NuSeal.EncodedOriginalSearchTrials

#print axioms NuSeal.EncodedOriginalSearchTrials.Bits

#print axioms NuSeal.EncodedOriginalSearchTrials.matrixWidth

#print axioms NuSeal.EncodedOriginalSearchTrials.matrixBits

#print axioms NuSeal.EncodedOriginalSearchTrials.inputWidth

#print axioms NuSeal.EncodedOriginalSearchTrials.outputWidth

#print axioms NuSeal.EncodedOriginalSearchTrials.fairSignature

#print axioms NuSeal.EncodedOriginalSearchTrials.signature

#print axioms NuSeal.EncodedOriginalSearchTrials.circuit

#print axioms NuSeal.EncodedOriginalSearchTrials.implementation

#print axioms NuSeal.EncodedOriginalSearchTrials.Trial

#print axioms NuSeal.EncodedOriginalSearchTrials.encodeTrial

#print axioms NuSeal.EncodedOriginalSearchTrials.law

#print axioms NuSeal.EncodedOriginalSearchTrials.circuit_law

#print axioms NuSeal.EncodedOriginalSearchTrials.bundleCircuit

#print axioms NuSeal.EncodedOriginalSearchTrials.bundleCircuit_law
