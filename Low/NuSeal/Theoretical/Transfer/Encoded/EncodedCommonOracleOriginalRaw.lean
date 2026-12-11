import Theoretical.Transfer.Encoded.EncodedCommonOracleOriginalQuery

/-! # The original oracle under an unchanged raw decoder kernel

The backend receives its context word and ciphertext vector verbatim, including
on noncanonical bit inputs. Only the mathematical typed experiment is induced
by encoding its own typed arguments. Canonical original executions refine that
experiment exactly; no equality with a context-normalizing interpreter is used.
-/
noncomputable section
namespace NuSeal.EncodedCommonOracle.Original
open EncodedOracleDAG EncodedKEEncryption
open EncodedOriginalPayload hiding Bits
open FiniteRealLaw InnerMatrixScheme
set_option maxHeartbeats 200000

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth : Nat}
  {ImageST ImageResponse : Type*}

local notation "PSize" => OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)
local notation "WitnessSize" => ConcreteKEExtraction.L g N
local notation "KnownSize" => KE.knownCount (ConcreteKEExtraction.K g N PSize) WitnessSize
local notation "CipherSize" => ciphertextLength WitnessSize KnownSize r codeWidth responseWidth

/-- The typed experiment induced by the raw primitive, with no raw-input
normalization inside the primitive interpreter. -/
def typedDecodeFromRaw {dWidth : Nat}
    (rawDecode : Bits (originalPublicWidth g N keyWidth+dWidth) →
      (Fin PSize → Bits CipherSize) → FiniteRealLaw Bool)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (cs : Fin PSize → ConcreteKEExtraction.Cipher g N PSize r (Bits codeWidth) (Bits responseWidth)) :
    FiniteRealLaw Bool :=
  rawDecode (encodePublicDescription g N keyWidth p d) (fun i => encodeCiphertext (cs i))

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  {OuterRT OuterST : Type*} [Fintype OuterST] [Nonempty OuterST]
  (outer : TwoMessageOT OuterRT OuterST (Bits keyWidth) (Bits responseWidth))
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : Bits (gcWidth (ConcreteKEExtraction.L g N) (KE.knownCount (ConcreteKEExtraction.K g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N))) (ConcreteKEExtraction.L g N)) r k fg (ConcreteKEExtraction.cap g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))) → FiniteRealLaw (Bits codeWidth))
  {dWidth : Nat}
  (rawDecode : Bits (originalPublicWidth g N keyWidth+dWidth) →
    (Fin (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) → Bits (ciphertextLength (ConcreteKEExtraction.L g N) (KE.knownCount (ConcreteKEExtraction.K g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N))) (ConcreteKEExtraction.L g N)) r codeWidth responseWidth)) → FiniteRealLaw Bool)

/-- A shared interpreter whose fresh backend receives every raw bit exactly
as wired. It never decodes and re-encodes the public context. -/
def rawRuntimeSemantics (menuWidth : Nat) :
    Semantics (EncodedCommonOracle.signature
      (encryptionSignature WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
        keyWidth codeWidth responseWidth) PSize menuWidth CipherSize
      (originalPublicWidth g N keyWidth+dWidth)
      (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))) :=
  (sumSemantics
        (σ := encryptionSignature WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
          keyWidth codeWidth responseWidth)
        (τ := backendSignature PSize menuWidth CipherSize (originalPublicWidth g N keyWidth+dWidth)
          (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))
        (primitiveSemantics (freshWidth := freshLength (WitnessSize+KnownSize) r) outer gcIO)
        (backendSemantics (L := PSize) (k := menuWidth) (w := CipherSize)
          (contextWidth := originalPublicWidth g N keyWidth+dWidth)
          (tapeWidth := repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))
          rawDecode))

set_option backward.isDefEq.respectTransparency false
-- Keep shared numeric widths opaque without blocking their interface aliases.
attribute [local irreducible] KEWitnessEncoding.witnessLength
  KEStatementEncoding.generatedKappa KESelectorCircuit.gateCapacity

attribute [local irreducible] circuit input
  EncodedOriginalPayload.oraclePayloadCircuit EncodedKEEncryption.Concrete.endpointCircuit
  EncodedKEEncryption.encryptionCircuit

-- Retain the original theorem’s section parameters.
set_option linter.unusedSectionVars false in
/-- Exact original common-oracle law under the unmodified raw backend. -/
theorem rawCircuit_exact (menuWidth : Nat)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (challenge : ConcreteKEExtraction.Cipher g N PSize r (Bits codeWidth) (Bits responseWidth)) :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N menuWidth dWidth imageOT).eval
      (rawRuntimeSemantics (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g N outer gcIO rawDecode menuWidth)
      (input (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N p d challenge) =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) (typedDecodeFromRaw (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N rawDecode) (p,d)).commonOracle
        (2^menuWidth) challenge).map (fun b _ => b) := by
  let E := ConcreteKEExtraction.experiment g N PSize outer imageOT
    (fun C => gcIO (GarblingCircuit.description C))
    (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) (typedDecodeFromRaw (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N rawDecode) (p,d)
  let codec := ciphertextEquiv WitnessSize KnownSize r codeWidth responseWidth
  have h := sampleCommonOracle_exact
    (σ := encryptionSignature WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
      keyWidth codeWidth responseWidth)
    (L := PSize) (k := menuWidth) (w := CipherSize)
    (keyBits := WitnessSize*keyWidth) (known := KnownSize)
    (contextWidth := originalPublicWidth g N keyWidth+dWidth)
    (tapeWidth := repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))
    (primitiveSemantics (freshWidth := freshLength (WitnessSize+KnownSize) r) outer gcIO) (rawDecode)
    (oraclePayloadCircuit g N keyWidth (WitnessSize*keyWidth) KnownSize dWidth)
    (EncodedKEEncryption.Concrete.endpointCircuit
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N PSize imageOT)
    (encodedExperiment E codec) (encodeCiphertext challenge) (flattenBlocks p.2)
    (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl false))
    (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl true))
    (encodePublicDescription g N keyWidth p d)
  have hpayload : ∀ b : Bool,
      samplePayloadLaw
        (oraclePayloadCircuit g N keyWidth (WitnessSize*keyWidth) KnownSize dWidth)
        (Fin.append (flattenBlocks p.2)
          (Fin.append (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl false))
            (Fin.append (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl true))
              (encodePublicDescription g N keyWidth p d)))) b = (encodedExperiment E codec).payload b := by
    intro b
    exact oraclePayloadCircuit_law g N keyWidth _ _ _ p d b
  have henc : ∀ b : Bool,
      (EncodedKEEncryption.Concrete.endpointCircuit
        (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        g N PSize imageOT).eval (primitiveSemantics (freshWidth := freshLength (WitnessSize+KnownSize) r) outer gcIO)
        (encryptionInput true (flattenBlocks p.2)
          (if b then KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl true)
            else KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl false))) =
        (encodedExperiment E codec).enc b := by
    intro b
    cases b <;> exact EncodedKEEncryption.Concrete.endpointCircuit_exact
      g N PSize imageOT outer gcIO p.2 _
  have hdecode : rawDecode (encodePublicDescription g N keyWidth p d) =
      (encodedExperiment E codec).decode := by
    funext cs
    change rawDecode (encodePublicDescription g N keyWidth p d) cs =
      rawDecode (encodePublicDescription g N keyWidth p d)
        (fun i => encodeCiphertext (decodeCiphertext (cs i)))
    simp only [encode_decode_ciphertext]
  have result := h hpayload henc hdecode
  rw [show encodeCiphertext challenge = codec challenge from rfl,
    encodedExperiment_commonOracle] at result
  simpa only [circuit, input, rawRuntimeSemantics, E, codec, ciphertextEquiv, Equiv.coe_fn_mk] using result


/-- One physical original KE challenge followed by the same raw oracle. -/
theorem rawQuery_exact (menuWidth : Nat)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (query : KE.Query WitnessSize) :
    (queryCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N menuWidth dWidth imageOT query).eval
      (rawRuntimeSemantics (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g N outer gcIO rawDecode menuWidth)
      (queryInput (keyWidth := keyWidth) g N p d) =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) (typedDecodeFromRaw (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N rawDecode) (p,d)).queryLaw
        (2^menuWidth)
        (ConcreteKEExtraction.probes g N PSize outer imageOT
          (fun C => gcIO (GarblingCircuit.description C)) (p,d)) query).map (fun b _ => b) := by
  rw [queryCircuit,queryInput,rawRuntimeSemantics,queryController_eval]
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
    ((typedDecodeFromRaw (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N rawDecode) p d) (2^menuWidth) query
  change (ConcreteKEExtraction.experiment g N PSize outer imageOT
    (fun C => gcIO (GarblingCircuit.description C))
    (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) (typedDecodeFromRaw (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N rawDecode) (p,d)).queryLaw
    (2^menuWidth)
    (ConcreteKEExtraction.probes g N PSize outer imageOT
      (fun C => gcIO (GarblingCircuit.description C)) (p,d)) query = _ at hq
  rw [hq]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind,expect_map]
  apply expect_congr
  intro challenge
  have hc := rawCircuit_exact g N outer imageOT gcIO rawDecode menuWidth p d challenge
  simp only [circuit,input,rawRuntimeSemantics] at hc
  rw [hc,expect_map]
  rfl

/-- Closed original query law on the full public sample and d, with no cached
known-input templates, precomputed statement, or bit-layout premise. -/
theorem rawPreprocessedQuery_exact (menuWidth : Nat)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (query : KE.Query WitnessSize) :
    (preprocessedQueryCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N menuWidth dWidth imageOT query).eval
      (rawRuntimeSemantics (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g N outer gcIO rawDecode menuWidth)
      (encodePublicDescription g N keyWidth p d) =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) (typedDecodeFromRaw (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N rawDecode) (p,d)).queryLaw
        (2^menuWidth)
        (ConcreteKEExtraction.probes g N PSize outer imageOT
          (fun C => gcIO (GarblingCircuit.description C)) (p,d)) query).map (fun b _ => b) := by
  rw [preprocessedQueryCircuit,EncodedOracleDAG.Circuit.eval_comp,
    EncodedOracleDAG.Circuit.eval_ofNand,EncodedOriginalPublicPreprocessing.circuit_eval,FiniteRealLaw.pure_bind]
  exact rawQuery_exact g N outer imageOT gcIO rawDecode menuWidth p d query

/-- The actual original padded menu, rather than an independently chosen J. -/
theorem rawOriginalQuery_exact
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (query : KE.Query WitnessSize) :
    (preprocessedQueryCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N (Nat.clog 2 PSize) dWidth imageOT query).eval
      (rawRuntimeSemantics (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g N outer gcIO rawDecode (Nat.clog 2 PSize))
      (encodePublicDescription g N keyWidth p d) =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) (typedDecodeFromRaw (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N rawDecode) (p,d)).queryLaw
        (nextPowerOfTwo PSize)
        (ConcreteKEExtraction.probes g N PSize outer imageOT
          (fun C => gcIO (GarblingCircuit.description C)) (p,d)) query).map (fun b _ => b) :=
  rawPreprocessedQuery_exact g N outer imageOT gcIO rawDecode (Nat.clog 2 PSize) p d query


end NuSeal.EncodedCommonOracle.Original
