import Theoretical.Encryption.Encoded.EncodedOriginalPublicT
import Theoretical.Source.EncodedSourceIORegenerationTest

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The actual original extractor returns its witness. The same one H result
and same complete sampled table feed the original count circuit. Keeping the
input retains code, compiler tape, original M key and every outer key. -/
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryWitness
open EncodedOracleDAG EncodedKEEncryption FiniteRealLaw InnerMatrixScheme
open EncodedOriginalPayload hiding Bits

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*}
local notation "PSize" => OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)
local notation "Lw" => ConcreteKEExtraction.L g N

/-- Actual witness-producing original controller, fixed before its public input. -/
def circuit (imageOT : CircuitOT r k fg ImageST ImageResponse) (n : Nat) (hn : 0<n) :=
  EncodedExtractionController.extraction
    (EncodedExtractionController.hCall
      (EncodedOriginalExtraction.querySignature (r := r) (k := k) (fg := fg)
        (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        (dWidth := dWidth) g N) (originalPublicWidth g N keyWidth) dWidth)
    (EncodedOriginalPublicPreprocessing.circuit g N PSize keyWidth dWidth)
    (fun row : Fin (Lw+2) =>
      (EncodedCommonOracle.Original.queryCircuit
        (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        g N (Nat.clog 2 PSize) dWidth imageOT (indexedKEQuery row)).inl
          (EncodedExtractionController.hSignature (originalPublicWidth g N keyWidth) dWidth)) n hn

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  {OuterRT OuterST : Type*} [Fintype OuterST] [Nonempty OuterST]
  (outer : TwoMessageOT OuterRT OuterST (Bits keyWidth) (Bits responseWidth))
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : Bits (gcWidth (ConcreteKEExtraction.L g N)
    (KE.knownCount (ConcreteKEExtraction.K g N
      (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))
      (ConcreteKEExtraction.L g N)) r k fg
    (ConcreteKEExtraction.cap g N
      (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))) →
    FiniteRealLaw (Bits codeWidth))
  (Hraw : Bits (originalPublicWidth g N keyWidth) → FiniteRealLaw (Bits dWidth))
  (rawDecode : Bits (originalPublicWidth g N keyWidth+dWidth) →
    (Fin (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) →
      Bits (ciphertextLength (ConcreteKEExtraction.L g N)
        (KE.knownCount (ConcreteKEExtraction.K g N
          (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))
          (ConcreteKEExtraction.L g N)) r codeWidth responseWidth)) → FiniteRealLaw Bool)

/-- Exact full witness law, including every bad key and failed estimation table. -/
theorem circuit_law (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)
    (p : OriginalPublic g N keyWidth) :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N imageOT (PublicExtraction.samplesPerQuery PSize Lw a0 kappa)
      (CountExtractorTM2.samplesPerQuery_pos PSize Lw a0 kappa ha hk)).eval
        (EncodedOriginalExtraction.Raw.semantics g N outer gcIO Hraw rawDecode)
        (encodeOriginalPublic g N keyWidth p) =
    PublicExtraction.extraction (EncodedOriginalPublicT.typedH g N Hraw)
      (EncodedOriginalPublicT.experiment g N outer imageOT gcIO rawDecode)
      (EncodedOriginalPublicT.probes g N outer imageOT gcIO) a0 kappa p := by
  rw [circuit, EncodedExtractionController.extraction_law]
  simp only [EncodedExtractionController.hCall, Circuit.eval_oracle,
    EncodedOriginalExtraction.Raw.semantics, sumSemantics, Circuit.eval_inl,
    leftSemantics_sum]
  apply eq_of_expect_eq
  intro test
  simp only [PublicExtraction.extraction, PublicExtraction.run,
    EncodedOriginalPublicT.typedH, EncodedOriginalPublicT.experiment,
    EncodedOriginalPublicT.probes, expect_bind, expect_map]
  apply expect_congr
  intro d
  have hprep := EncodedOriginalPublicPreprocessing.circuit_eval g N PSize keyWidth dWidth p d
  change (EncodedOriginalPublicPreprocessing.circuit g N PSize keyWidth dWidth).eval
    (Fin.append (encodeOriginalPublic g N keyWidth p) d) =
      EncodedCommonOracle.Original.queryInput g N p d at hprep
  rw [hprep]
  have hquery (row : Fin (Lw+2)) :=
    EncodedCommonOracle.Original.rawQuery_exact g N outer imageOT gcIO rawDecode
      (Nat.clog 2 PSize) p d (indexedKEQuery row)
  simp_rw [hquery]
  have hbit (μ : FiniteRealLaw Bool) :
      (μ.map (fun b => fun _ : Fin 1 => b)).map (fun y => y 0) = μ := by
    apply eq_of_expect_eq
    intro f
    simp only [expect_map]
  simp_rw [hbit]
  rfl

/-- One public regeneration and one extractor, retaining their actual full output. -/
def rebuildCircuit (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :=
  EncodedSourceIORegeneration.sourceTest g N keyWidth
    ((circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT
      (PublicExtraction.samplesPerQuery PSize Lw a0 kappa)
      (CountExtractorTM2.samplesPerQuery_pos PSize Lw a0 kappa ha hk)).keepInput)

variable [Fintype OuterRT] [Nonempty OuterRT]

def semantics := sumSemantics
  (EncodedSourceIORegeneration.primitiveSemantics
    (tape := EncodedOriginalPublicGeneration.tapeWidth g N) outer)
  (EncodedOriginalExtraction.Raw.semantics g N outer gcIO Hraw rawDecode)

/-- Bit representation of exactly the rebuilt context and its extracted witness. -/
def encodeRebuilt (code : Bits s)
    (out : (CompiledPublicData.Tape g N × Generated.Extra g N) ×
      (Fin (CompiledPublicData.length g N) → Bits keyWidth) × Bits Lw) :
    Bits (originalPublicWidth g N keyWidth+Lw) :=
  Fin.append (encodeOriginalPublic g N keyWidth ((code,out.1),out.2.1)) out.2.2

/-- The retained witness comes from the same extraction; no H or query rerun. -/
theorem rebuildCircuit_law (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)
    (code : Bits s) :
    (rebuildCircuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk).eval
        (semantics g N outer gcIO Hraw rawDecode) code =
    (PublicSourceReduction.rebuild
      (ConcretePublicModel.publicData g N (Generated.metadata g N)) outer.first
      (EncodedOriginalPublicT.typedH g N Hraw)
      (EncodedOriginalPublicT.experiment g N outer imageOT gcIO rawDecode)
      (EncodedOriginalPublicT.probes g N outer imageOT gcIO) a0 kappa code).map
        (encodeRebuilt g N code) := by
  rw [rebuildCircuit, semantics, EncodedSourceIORegeneration.sourceTest_law]
  simp only [Circuit.eval_keepInput]
  simp_rw [circuit_law g N outer imageOT gcIO Hraw rawDecode a0 kappa ha hk]
  apply eq_of_expect_eq
  intro test
  simp only [PublicSourceReduction.rebuild, expect_bind, expect_map, encodeRebuilt]
  rfl

end NuSeal.EncodedOriginalRecoveryWitness

#print axioms NuSeal.EncodedOriginalRecoveryWitness.circuit

#print axioms NuSeal.EncodedOriginalRecoveryWitness.circuit_law

#print axioms NuSeal.EncodedOriginalRecoveryWitness.rebuildCircuit

#print axioms NuSeal.EncodedOriginalRecoveryWitness.semantics

#print axioms NuSeal.EncodedOriginalRecoveryWitness.encodeRebuilt

#print axioms NuSeal.EncodedOriginalRecoveryWitness.rebuildCircuit_law
