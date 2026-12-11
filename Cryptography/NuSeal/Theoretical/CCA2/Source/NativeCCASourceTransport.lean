import Theoretical.CCA2.Source.NativeCCASourceMean
import Theoretical.CCA2.Games.NativeCCAResponseOriginal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! Transport the whole honest record and the actual response together.
The observed CCA advantage samples the original full KeyGen, without any
restriction to good keys. Equality transport changes only source dimensions.
-/
namespace NuSeal.NativeCCA.SourceTransport
open EncodedOracleDAG FiniteRealLaw ClassicalOracleBackend
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms
open EncodedClassicalOriginalRecoveryData

variable {sg mg N r k fg outerRT outerST keyWidth codeWidth responseWidth a capacity ell ctx st : Nat}
  (data : EncodedOriginalNativeHonestData.Data sg mg N r k fg codeWidth a capacity)
  (outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (hcorrect : outer.Correct)
  {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  (imageOT : CircuitOT r k fg ImageST ImageResponse)

abbrev base := EquivalentKeyNativeEncryption.Original.primitive data.graph outer data.gcIO imageOT

variable
  (source0 : SamplingTwoStage.First (base data outer imageOT) ell N ((originalPublicWidth data.graph N keyWidth+0)+ctx) st)
  (source1 : SamplingTwoStage.Second (base data outer imageOT) ell N ((originalPublicWidth data.graph N keyWidth+0)+ctx) st)

def response (j : Fin ell) := ResponseCircuit.primitive (base data outer imageOT) source0 source1 j

def record (j : Fin ell) : Instance sg mg N r k fg outerRT outerST keyWidth codeWidth responseWidth 0 a capacity :=
  ⟨data.graph,⟨outer,data.gcIO,EncodedINDClassical.emptyDescription (originalPublicWidth data.graph N keyWidth),
    (ResponseINDAdapter.adversary (response data outer imageOT source0 source1 j)).fresh⟩,data.source,hcorrect⟩

variable (hN : 16 ≤ N) (ha : a=SourcePaddingCircuit.originalLength N hN)
  (hc : capacity=SourcePaddingCircuit.originalCapacity N hN)

def mean (j : Fin ell) : ℝ :=
  EncodedINDClassicalNative.Data.indMean hN
    ((record data outer hcorrect imageOT source0 source1 j).toOriginal hN ha hc) imageOT
    (EncodedINDClassicalNative.Data.transportAttack (record data outer hcorrect imageOT source0 source1 j)
      (ResponseINDAdapter.adversary (response data outer imageOT source0 source1 j)) hN ha hc)

def ccaAdvantage : ℝ := by
  subst a
  subst capacity
  let keys := OriginalAlgorithms.fullKeyGen N hN data.graph (OuterRT := Bits outerRT)
    (fun code => data.source.law code.serialize.bits)
  let pub := fun sample => encodePublicDescription data.graph N keyWidth
    (OriginalAlgorithms.publicProjection N hN data.graph (outer.toOT hcorrect).first sample) (fun i : Fin 0 => Fin.elim0 i)
  let dec := RawEncryption.rawDecrypt hN data.graph outer data.execute hcorrect
  exact |(GlobalReduction.realMean keys (uniform (Bits ctx)) pub (ResponseAlignment.bitEnc (base data outer imageOT)) dec
    (ResponseGame.first (base data outer imageOT) source0) (ResponseGame.second (base data outer imageOT) source1) true -
    GlobalReduction.realMean keys (uniform (Bits ctx)) pub (ResponseAlignment.bitEnc (base data outer imageOT)) dec
    (ResponseGame.first (base data outer imageOT) source0) (ResponseGame.second (base data outer imageOT) source1) false)/2|

omit [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse] in
theorem ccaAdvantage_nonneg : 0 ≤ ccaAdvantage data outer hcorrect imageOT source0 source1 hN ha hc := by
  subst a
  subst capacity
  exact abs_nonneg _

def loss : ℝ :=
  ((Frontend.publicCalls source0.program+Frontend.publicCalls source1.program : Nat) : ℝ)/(2:ℝ)^ell +
  ((Frontend.publicCalls source0.program+Frontend.publicCalls source1.program+1 : Nat) : ℝ)*ell*((2:ℝ)^N)⁻¹ +
  ((Frontend.decryptCalls source0.program+Frontend.decryptCalls source1.program : Nat) : ℝ)*((2:ℝ)^N)⁻¹

theorem cca_to_mean [NeZero ell] (hData : data.Correct) :
    ∃ j : Fin ell, ccaAdvantage data outer hcorrect imageOT source0 source1 hN ha hc ≤
      2*ell*|mean data outer hcorrect imageOT source0 source1 hN ha hc j|+
        loss data outer imageOT source0 source1 := by
  subst a
  subst capacity
  let keys := OriginalAlgorithms.fullKeyGen N hN data.graph (OuterRT := Bits outerRT)
    (fun code => data.source.law code.serialize.bits)
  let pub := fun sample => encodePublicDescription data.graph N keyWidth
    (OriginalAlgorithms.publicProjection N hN data.graph (outer.toOT hcorrect).first sample) (fun i : Fin 0 => Fin.elim0 i)
  let dec := RawEncryption.rawDecrypt hN data.graph outer data.execute hcorrect
  obtain ⟨j,hj⟩ := ResponseGame.cca_to_actual_bit (base data outer imageOT) source0 source1 keys pub dec
    ((fun _ _ => false),(fun _ => false),false,(fun _ _ => false)) (((2:ℝ)^N)⁻¹) (by positivity) (by
      intro sample hs bit
      have hl := RawEncryption.decoded_raw_law hN data.graph outer data.gcIO imageOT data.execute hcorrect sample bit
      have hp := congrArg (fun law : FiniteRealLaw (Option Bool) => law.prob (fun out => out ≠ some bit)) hl
      rw [prob_map,prob_map] at hp
      exact (hp.trans_lt (OriginalSchemeReliability.honestKey_error_lt N hN data.graph
        (fun code => data.source.law code.serialize.bits) hData.1 (outer.toOT hcorrect) imageOT
        (fun code => data.gcIO.law (GarblingCircuit.description code)) data.execute hData.2 sample hs bit)).le)
  have hmean := SourceMean.mean_eq hN (record data outer hcorrect imageOT source0 source1 j) imageOT
    (response data outer imageOT source0 source1 j)
  have hkey : ((SourceMean.algorithms hN (record data outer hcorrect imageOT source0 source1 j) imageOT).keyLaw.map
      (SourceMean.publicBits hN (record data outer hcorrect imageOT source0 source1 j))) = keys.map pub := by
    have hsource : EncodedOriginalRecoverySource.typedSourceIO hN
        (QuantumOracleBackend.fromClassical data.source) = (fun code => data.source.law code.serialize.bits) := by
      funext code
      exact QuantumOracleBackend.fromClassical_law _ _
    have hk := OriginalAlgorithms.fullKeyGen_public N hN data.graph
      (EncodedOriginalRecoverySource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))
      (outer.toOT hcorrect).first
    change (OriginalAlgorithms.fullKeyGen N hN data.graph
      (EncodedOriginalRecoverySource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))).map
        (OriginalAlgorithms.publicProjection N hN data.graph (outer.toOT hcorrect).first) =
      (SourceMean.algorithms hN (record data outer hcorrect imageOT source0 source1 j) imageOT).keyLaw at hk
    conv_lhs at hk => rw [hsource]
    rw [← hk]
    exact map_map _ _ _
  have hbit (b : Bool) : SourceMean.bitLaw hN (record data outer hcorrect imageOT source0 source1 j) imageOT
      (response data outer imageOT source0 source1 j) b =
      ResponseGame.bitLaw (base data outer imageOT) source0 source1 (keys.map pub) j b := by
    unfold SourceMean.bitLaw
    rw [hkey]
    rfl
  rw [hbit false,hbit true] at hmean
  refine ⟨j,?_⟩
  change _ ≤ 2*ell*|EncodedINDClassicalNative.Data.indMean hN
    (record data outer hcorrect imageOT source0 source1 j) imageOT
    (ResponseINDAdapter.adversary (response data outer imageOT source0 source1 j))|+_
  rw [hmean]
  simpa only [ccaAdvantage,loss,add_assoc] using hj

end NuSeal.NativeCCA.SourceTransport
