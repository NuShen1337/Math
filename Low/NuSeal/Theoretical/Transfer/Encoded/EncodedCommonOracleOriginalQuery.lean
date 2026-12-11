import Theoretical.Transfer.Encoded.EncodedCommonOracleOriginal
import Theoretical.Transfer.Encoded.EncodedCommonOracleQuery
import Theoretical.Encryption.Encoded.EncodedOriginalPublicPreprocessing

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Original KE baseline and probe queries
One actual KE challenge is followed by exactly the original common oracle.
The query is a fixed public table coordinate. There is no extra H invocation.
-/
noncomputable section
namespace NuSeal.EncodedCommonOracle.Original
open EncodedOracleDAG EncodedKEEncryption
open EncodedOriginalPayload hiding Bits
open FiniteRealLaw InnerMatrixScheme
set_option maxHeartbeats 1000000

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth : Nat}
  {ImageST ImageResponse : Type*}

local notation "PSize" => OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)
local notation "WitnessSize" => ConcreteKEExtraction.L g N
local notation "KnownSize" => KE.knownCount (ConcreteKEExtraction.K g N PSize) WitnessSize
local notation "CipherSize" => ciphertextLength WitnessSize KnownSize r codeWidth responseWidth

/-- Physical baseline/probe challenge preparation followed by the common graph. -/
def queryCircuit (menuWidth dWidth : Nat) (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (query : KE.Query WitnessSize) :
    Circuit (EncodedCommonOracle.signature
      (encryptionSignature WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
        keyWidth codeWidth responseWidth) PSize menuWidth CipherSize
      (originalPublicWidth g N keyWidth+dWidth)
      (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))
      (queryInputs (WitnessSize*keyWidth) (ConcreteKEExtraction.K g N PSize) WitnessSize
        (originalPublicWidth g N keyWidth+dWidth)) 1 :=
  queryController (L := PSize) (k := menuWidth) (w := CipherSize)
    (keyBits := WitnessSize*keyWidth) (kappa := ConcreteKEExtraction.K g N PSize) (Lw := WitnessSize)
    (contextWidth := originalPublicWidth g N keyWidth+dWidth)
    (oraclePayloadCircuit g N keyWidth (WitnessSize*keyWidth) KnownSize dWidth)
    (EncodedKEEncryption.Concrete.endpointCircuit
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N PSize imageOT) query

def queryInput {dWidth : Nat} (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :=
  encodeQueryInput (Lw := WitnessSize) (flattenBlocks p.2)
    (ConcretePublicModel.statement g N PSize p) (encodePublicDescription g N keyWidth p d)

/-- The complete query graph receives only the original encoded P,d. Its
NAND preprocessor computes the KE statement from code and compiler tape once. -/
def preprocessedQueryCircuit (menuWidth dWidth : Nat)
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (query : KE.Query WitnessSize) :=
  (EncodedOracleDAG.Circuit.ofNand
    (EncodedOriginalPublicPreprocessing.circuit g N PSize keyWidth dWidth)).comp
      (queryCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        g N menuWidth dWidth imageOT query)

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  {OuterRT OuterST : Type*} [Fintype OuterST] [Nonempty OuterST]
  (outer : TwoMessageOT OuterRT OuterST (Bits keyWidth) (Bits responseWidth))
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : Bits (gcWidth (ConcreteKEExtraction.L g N) (KE.knownCount (ConcreteKEExtraction.K g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N))) (ConcreteKEExtraction.L g N)) r k fg (ConcreteKEExtraction.cap g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))) → FiniteRealLaw (Bits codeWidth))
  {dWidth : Nat}
  (decode : OriginalPublic g N keyWidth → Bits dWidth →
    (Fin (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) → ConcreteKEExtraction.Cipher g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) r (Bits codeWidth) (Bits responseWidth)) →
      FiniteRealLaw Bool)

/-- Unconditional equality to the original baseline/probe law, rather than
merely equality of a success probability or a conditioned good-event law. -/
theorem query_exact (menuWidth : Nat)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (query : KE.Query WitnessSize) :
    (queryCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N menuWidth dWidth imageOT query).eval
      (runtimeSemantics (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g N outer gcIO decode menuWidth)
      (queryInput (keyWidth := keyWidth) g N p d) =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) decode (p,d)).queryLaw
        (2^menuWidth)
        (ConcreteKEExtraction.probes g N PSize outer imageOT
          (fun C => gcIO (GarblingCircuit.description C)) (p,d)) query).map (fun b _ => b) := by
  rw [queryCircuit,queryInput,runtimeSemantics,queryController_eval]
  have he := EncodedKEEncryption.Concrete.endpointCircuit_exact
    g N PSize imageOT outer gcIO p.2
    (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) query)
  change (EncodedKEEncryption.Concrete.endpointCircuit
    (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
    g N PSize imageOT).eval (primitiveSemantics (freshWidth := freshLength (WitnessSize+KnownSize) r)
          (descriptorWidth := gcWidth WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize))
          (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) outer gcIO)
    (encryptionInput true (flattenBlocks p.2)
      (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) query)) = _ at he
  rw [he]
  have hq := KE.orientedExperiment_queryLaw
    (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N) p)
    outer imageOT.toOT.first
    (fun q => gcIO (GarblingCircuit.description (GarblingCircuit.optionCode imageOT.firstCircuit q)))
    (ConcreteKEExtraction.circuit g N PSize) p.2 (ConcretePublicModel.statement g N PSize p)
    (decode p d) (2^menuWidth) query
  change (ConcreteKEExtraction.experiment g N PSize outer imageOT
    (fun C => gcIO (GarblingCircuit.description C))
    (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) decode (p,d)).queryLaw
    (2^menuWidth)
    (ConcreteKEExtraction.probes g N PSize outer imageOT
      (fun C => gcIO (GarblingCircuit.description C)) (p,d)) query = _ at hq
  rw [hq]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind,expect_map]
  apply expect_congr
  intro challenge
  have hc := circuit_exact g N outer imageOT gcIO decode menuWidth p d challenge
  change (sampleCommonOracle _ _).eval _
    (encodeSampleInput (encodeCiphertext challenge) _ _ _ _) = _ at hc
  simp only [runtimeSemantics] at hc
  rw [hc,expect_map]
  rfl

/-- Closed original query law on the full public sample and d, with no cached
known-input templates, precomputed statement, or bit-layout premise. -/
theorem preprocessedQuery_exact (menuWidth : Nat)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (query : KE.Query WitnessSize) :
    (preprocessedQueryCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N menuWidth dWidth imageOT query).eval
      (runtimeSemantics (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g N outer gcIO decode menuWidth)
      (encodePublicDescription g N keyWidth p d) =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) decode (p,d)).queryLaw
        (2^menuWidth)
        (ConcreteKEExtraction.probes g N PSize outer imageOT
          (fun C => gcIO (GarblingCircuit.description C)) (p,d)) query).map (fun b _ => b) := by
  rw [preprocessedQueryCircuit,EncodedOracleDAG.Circuit.eval_comp,
    EncodedOracleDAG.Circuit.eval_ofNand,EncodedOriginalPublicPreprocessing.circuit_eval,FiniteRealLaw.pure_bind]
  exact query_exact g N outer imageOT gcIO decode menuWidth p d query

/-- The actual original padded menu, rather than an independently chosen J. -/
theorem originalQuery_exact
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (query : KE.Query WitnessSize) :
    (preprocessedQueryCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N (Nat.clog 2 PSize) dWidth imageOT query).eval
      (runtimeSemantics (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g N outer gcIO decode (Nat.clog 2 PSize))
      (encodePublicDescription g N keyWidth p d) =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) decode (p,d)).queryLaw
        (nextPowerOfTwo PSize)
        (ConcreteKEExtraction.probes g N PSize outer imageOT
          (fun C => gcIO (GarblingCircuit.description C)) (p,d)) query).map (fun b _ => b) :=
  preprocessedQuery_exact g N outer imageOT gcIO decode (Nat.clog 2 PSize) p d query

end NuSeal.EncodedCommonOracle.Original
