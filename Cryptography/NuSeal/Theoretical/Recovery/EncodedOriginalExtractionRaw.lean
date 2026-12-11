import Theoretical.Recovery.EncodedOriginalExtraction
import Theoretical.Transfer.Encoded.EncodedCommonOracleOriginalRaw

/-! The same complete T graph with raw H and fresh decoder programs. No host
normalization of arbitrary public inputs is inserted into either primitive. -/
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedOriginalExtraction.Raw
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

def semantics : Semantics (sumSignature
    (querySignature (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) g N)
    (EncodedExtractionController.hSignature (originalPublicWidth g N keyWidth) dWidth)) :=
  sumSemantics
    (EncodedCommonOracle.Original.rawRuntimeSemantics (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N outer gcIO rawDecode (Nat.clog 2 PSize))
    (fun _ => Hraw)

/-- Exact finite law of the entire same-key test, on every original public key. -/
theorem circuit_law (n : Nat) (hn : 0<n) (p : OriginalPublic g N keyWidth) :
    ((circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N imageOT n hn).eval
      (semantics g N outer gcIO Hraw rawDecode) (encodeOriginalPublic g N keyWidth p)).map
        (fun out => out 0) =
    (Hraw (encodeOriginalPublic g N keyWidth p)).bind (fun d =>
      (fixedKeySamples (fun row : Fin (Lw+2) =>
        (ConcreteKEExtraction.experiment g N PSize outer imageOT
          (fun C => gcIO (GarblingCircuit.description C))
          (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r) (keyWidth := keyWidth)
            (codeWidth := codeWidth) (responseWidth := responseWidth) g N rawDecode) (p,d)).queryLaw
            (nextPowerOfTwo PSize)
            (ConcreteKEExtraction.probes g N PSize outer imageOT
              (fun C => gcIO (GarblingCircuit.description C)) (p,d)) (indexedKEQuery row)) n).map
                (fun table => ConcretePublicModel.verify g N p (countExtractor table))) := by
  unfold circuit semantics
  have h := EncodedExtractionController.onceTest_law (length := Lw)
    (EncodedCommonOracle.Original.rawRuntimeSemantics (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N outer gcIO rawDecode (Nat.clog 2 PSize))
    Hraw
    (EncodedOriginalPublicPreprocessing.circuit g N PSize keyWidth dWidth)
    (fun row : Fin (Lw+2) => EncodedCommonOracle.Original.queryCircuit
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N (Nat.clog 2 PSize) dWidth imageOT (indexedKEQuery row)) n
    (EncodedOriginalPublicTest.circuit g N PSize keyWidth n hn)
    (encodeOriginalPublic g N keyWidth p)
  refine (congrArg (fun μ : FiniteRealLaw (Bits 1) => μ.map (fun out => out 0)) h).trans ?_
  apply eq_of_expect_eq
  intro test
  simp only [expect_map,expect_bind]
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
  apply expect_congr
  intro table
  exact congrArg test (EncodedOriginalPublicTest.circuit_eval g N PSize keyWidth n hn p table)

end NuSeal.EncodedOriginalExtraction.Raw
