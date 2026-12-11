import Theoretical.Recovery.EncodedOriginalExtractionRaw
import Theoretical.Source.EncodedSourceIORegenerationTest

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The actual public T, with the original sample schedule and all KeyGen
branches, is identified with the test used in the existing security reduction. -/
noncomputable section
namespace NuSeal.EncodedOriginalPublicT
open EncodedOracleDAG EncodedKEEncryption FiniteRealLaw InnerMatrixScheme
open EncodedOriginalPayload hiding Bits

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*}
local notation "PSize" => OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)
local notation "Lw" => ConcreteKEExtraction.L g N
local notation "KnownSize" => KE.knownCount (ConcreteKEExtraction.K g N PSize) Lw
local notation "CipherSize" => ciphertextLength Lw KnownSize r codeWidth responseWidth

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

def typedH (p : OriginalPublic g N keyWidth) : FiniteRealLaw (Bits dWidth) :=
  Hraw (encodeOriginalPublic g N keyWidth p)

def experiment := ConcreteKEExtraction.experiment g N PSize outer imageOT
  (fun C => gcIO (GarblingCircuit.description C))
  (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N))
  (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r) (keyWidth := keyWidth)
    (codeWidth := codeWidth) (responseWidth := responseWidth) g N rawDecode)

def probes := ConcreteKEExtraction.probes (Extra := Generated.Extra g N) (Desc := Bits dWidth)
  g N PSize outer imageOT
  (fun C => gcIO (GarblingCircuit.description C))

def circuit (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :=
  EncodedOriginalExtraction.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
    (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT
    (PublicExtraction.samplesPerQuery PSize Lw a0 kappa)
    (CountExtractorTM2.samplesPerQuery_pos PSize Lw a0 kappa ha hk)

def testOnBits (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)
    (x : Bits (originalPublicWidth g N keyWidth)) : FiniteRealLaw Bool :=
  ((circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N imageOT a0 kappa ha hk).eval
    (EncodedOriginalExtraction.Raw.semantics g N outer gcIO Hraw rawDecode) x).map (fun out => out 0)

/-- Exact original T, including every failed estimate and malformed descriptor
outcome of the supplied bounded raw decoder. No Good predicate is executed. -/
theorem testOnBits_eq (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)
    (p : OriginalPublic g N keyWidth) :
    testOnBits g N outer imageOT gcIO Hraw rawDecode a0 kappa ha hk
      (encodeOriginalPublic g N keyWidth p) =
    PublicExtraction.test (typedH g N Hraw)
      (experiment g N outer imageOT gcIO rawDecode) (probes g N outer imageOT gcIO)
      (ConcretePublicModel.verify g N) a0 kappa p := by
  rw [testOnBits,circuit,EncodedOriginalExtraction.Raw.circuit_law]
  apply eq_of_expect_eq
  intro f
  simp only [PublicExtraction.test,PublicExtraction.extraction,PublicExtraction.run,
    typedH,experiment,probes,expect_bind,expect_map]

/-- This identity applies to every key law, hence to the full actual original
KeyGen without any conditioning on good keys or successful inner decryption. -/
theorem allKeyGen_acceptance (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)
    (keyLaw : FiniteRealLaw (OriginalPublic g N keyWidth)) :
    (keyLaw.map (encodeOriginalPublic g N keyWidth)).kernelAcceptance
      (testOnBits g N outer imageOT gcIO Hraw rawDecode a0 kappa ha hk) =
    keyLaw.kernelAcceptance (PublicExtraction.test (typedH g N Hraw)
      (experiment g N outer imageOT gcIO rawDecode) (probes g N outer imageOT gcIO)
      (ConcretePublicModel.verify g N) a0 kappa) := by
  simp only [kernelAcceptance_eq,expect_map]
  apply expect_congr
  intro p
  rw [testOnBits_eq]

/-- The existing concentration/common-selector proof now lower-bounds the
acceptance of this actual encoded controller on the full original key law. -/
theorem actual_test_good_mass (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)
    (keyLaw : FiniteRealLaw (OriginalPublic g N keyWidth)) (beta : ℝ)
    (hbeta : beta ≤ (orientedThreshold a0 PSize : ℝ)/16)
    (hendpoints : PublicExtraction.CommonEndpoints
      (experiment g N outer imageOT gcIO rawDecode) (probes g N outer imageOT gcIO)
      (ConcretePublicModel.verify g N) beta) :
    (freshContext keyLaw (typedH g N Hraw)).prob
      (PublicExtraction.Good (experiment g N outer imageOT gcIO rawDecode) a0) *
        (1-(1/2 : ℝ)^kappa) ≤
      (keyLaw.map (encodeOriginalPublic g N keyWidth)).kernelAcceptance
        (testOnBits g N outer imageOT gcIO Hraw rawDecode a0 kappa ha hk) := by
  rw [allKeyGen_acceptance]
  exact PublicExtraction.public_test_good_mass keyLaw (typedH g N Hraw)
    (experiment g N outer imageOT gcIO rawDecode) (probes g N outer imageOT gcIO)
    (ConcretePublicModel.verify g N) a0 kappa beta ha hk hbeta hendpoints

end NuSeal.EncodedOriginalPublicT
