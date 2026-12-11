import Theoretical.CCA2.Source.NativeCCASourceResources

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! Exact ordinary-IND mean identity for the response inserted into original
source-recovery data. The full key law and once-only empty description stage
are kept; their public marginal is identified without conditioning on keys.
-/
namespace NuSeal.NativeCCA.SourceMean
open EncodedOracleDAG FiniteRealLaw ClassicalOracleBackend
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms EncodedClassicalOriginalRecoveryData

variable {sg mg N r k fg outerRT outerST keyWidth codeWidth responseWidth : Nat}
  (hN : 16 ≤ N)
  (data : Instance sg mg N r k fg outerRT outerST keyWidth codeWidth responseWidth 0
    (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN))
  {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  (imageOT : CircuitOT r k fg ImageST ImageResponse)

abbrev algorithms := EncodedINDClassicalNative.Data.algorithms hN data imageOT
abbrev encryption := EquivalentKeyNativeEncryption.Original.primitive data.graph data.programs.outer data.programs.gcIO imageOT
def publicBits (pub : OriginalPublic data.graph N keyWidth) : Bits (originalPublicWidth data.graph N keyWidth+0) :=
  encodePublicDescription data.graph N keyWidth pub (fun i : Fin 0 => Fin.elim0 i)

theorem encodePublic_zero (pub : OriginalPublic data.graph N keyWidth) (d : Bits 0) :
    EncodedINDClassicalNative.encodePublic (N := N) (keyWidth := keyWidth) data.graph (pub,d) = publicBits hN data pub := by
  have hd : d = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hd]
  rfl

theorem ciphertextLaw_eq (pub : OriginalPublic data.graph N keyWidth) (d : Bits 0) (b : Bool) :
    EncodedINDClassical.Honest.ciphertextLaw ((algorithms hN data imageOT).experiment (pub,d))
      (EncodedINDClassicalNative.encodeCipher (N := N) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth) data.graph) b =
      (encryption hN data imageOT).law (Fin.append (publicBits hN data pub) (fun _ : Fin 1 => b)) := by
  change EncodedINDClassical.Honest.ciphertextLaw
    (EncodedOriginalPublicT.experiment data.graph N (data.programs.outer.toOT data.correct) imageOT
      (QuantumOracleBackend.fromClassical data.programs.gcIO).law data.programs.toQuantum.rawDecode (pub,d)) _ b = _
  have hgc : (QuantumOracleBackend.fromClassical data.programs.gcIO).law = data.programs.gcIO.law := by
    funext x
    exact QuantumOracleBackend.fromClassical_law _ _
  rw [hgc]
  have hd : d = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hd]
  exact (EquivalentKeyNativeEncryption.Original.primitive_law data.graph data.programs.outer data.programs.gcIO imageOT
    data.correct data.programs.toQuantum.rawDecode pub _ b).symm

variable (response : Primitive ((originalPublicWidth data.graph N keyWidth+0)+
  payloadWidth data.graph N*cipherWidth data.graph N r codeWidth responseWidth) 1)

noncomputable def bitLaw (b : Bool) : FiniteRealLaw Bool :=
  ((algorithms hN data imageOT).keyLaw.map (publicBits hN data)).bind fun pub =>
    ((encryption hN data imageOT).law (Fin.append pub (fun _ : Fin 1 => b))).bind fun cipher =>
      (response.law (Fin.append pub cipher)).map (fun out => out (0 : Fin 1))

theorem mean_eq :
    EncodedINDClassicalNative.Data.indMean hN data imageOT (ResponseINDAdapter.adversary response) =
      signedAdvantage (bitLaw hN data imageOT response false) (bitLaw hN data imageOT response true) id := by
  conv_rhs =>
    simp only [bitLaw]
    rw [EncodedINDClassical.mixture_signed]
  unfold EncodedINDClassicalNative.Data.indMean EncodedINDClassical.Average.indMean
  simp only [expect_map,freshContext,expect_joint]
  apply expect_congr
  intro pub
  have hctx (d : Bits 0) :
      signedAdvantage
        ((ResponseINDAdapter.adversary response).indLaw
          (EncodedINDClassicalNative.encodePublic (N := N) (keyWidth := keyWidth) data.graph (pub,d))
          (EncodedINDClassical.Honest.ciphertextLaw ((algorithms hN data imageOT).experiment (pub,d))
            (EncodedINDClassicalNative.encodeCipher (N := N) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth) data.graph)) false)
        ((ResponseINDAdapter.adversary response).indLaw
          (EncodedINDClassicalNative.encodePublic (N := N) (keyWidth := keyWidth) data.graph (pub,d))
          (EncodedINDClassical.Honest.ciphertextLaw ((algorithms hN data imageOT).experiment (pub,d))
            (EncodedINDClassicalNative.encodeCipher (N := N) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth) data.graph)) true) id =
      signedAdvantage
        (((encryption hN data imageOT).law (Fin.append (publicBits hN data pub) (fun _ : Fin 1 => false))).bind
          (fun cipher => (response.law (Fin.append (publicBits hN data pub) cipher)).map (fun out => out 0)))
        (((encryption hN data imageOT).law (Fin.append (publicBits hN data pub) (fun _ : Fin 1 => true))).bind
          (fun cipher => (response.law (Fin.append (publicBits hN data pub) cipher)).map (fun out => out 0))) id := by
    rw [encodePublic_zero,ResponseINDAdapter.ind_law,ResponseINDAdapter.ind_law,ciphertextLaw_eq,ciphertextLaw_eq]
  simp only [hctx,expect_const]

end NuSeal.NativeCCA.SourceMean
