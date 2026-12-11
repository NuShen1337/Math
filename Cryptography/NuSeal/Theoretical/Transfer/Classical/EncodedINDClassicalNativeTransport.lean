import Theoretical.Transfer.Classical.EncodedINDClassicalNativeExperiment
import Theoretical.Recovery.EncodedClassicalOriginalRecoveryData

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Equality transport moves the actual native record and the two-stage NAND
attack together. The same full original KeyGen law is retained throughout. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedINDClassicalNative
open EncodedOracleDAG FiniteRealLaw EncodedOriginalQuantumPrograms
open EncodedOriginalPayload hiding Bits
open EncodedINDClassical EncodedClassicalOriginalRecoveryData

namespace Data
variable {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth a capacity st : Nat}

abbrev Attack (data : Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth 0 a capacity)
    (st : Nat) :=
  Adversary (originalPublicWidth data.graph N keyWidth+0)
    (payloadWidth data.graph N*cipherWidth data.graph N r codeWidth responseWidth) st

def withIND (data : Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth 0 a capacity)
    (A : Attack data st) (flip : Bool) :
    Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth 0 a capacity where
  graph := data.graph
  programs := EncodedINDClassicalNative.withIND data.graph data.programs A flip
  source := data.source
  correct := data.correct

def transportAttack
    (data : Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth 0 a capacity)
    (A : Attack data st) (hN : 16≤N)
    (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : capacity=SourcePaddingCircuit.originalCapacity N hN) :
    Attack (data.toOriginal hN ha hc) st := by
  subst a
  subst capacity
  exact A

theorem toOriginal_withIND
    (data : Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth 0 a capacity)
    (A : Attack data st) (flip : Bool) (hN : 16≤N)
    (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : capacity=SourcePaddingCircuit.originalCapacity N hN) :
    (withIND data A flip).toOriginal hN ha hc =
      withIND (data.toOriginal hN ha hc) (transportAttack data A hN ha hc) flip := by
  subst a
  subst capacity
  rfl

variable (hN : 16≤N)
  (data : Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth 0
    (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN))
  {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  (imageOT : CircuitOT r k fg ImageST ImageResponse)

def algorithms := EncodedOriginalRecoverySource.algorithms hN data.graph data.programs.toQuantum
  (QuantumOracleBackend.fromClassical data.source) data.correct imageOT

def indMean (A : Attack data st) : ℝ :=
  Average.indMean (algorithms hN data imageOT).keyLaw (algorithms hN data imageOT).prepare
    (algorithms hN data imageOT).experiment
    (encodePublic (N := N) (keyWidth := keyWidth) data.graph)
    (encodeCipher (N := N) (r := r) (codeWidth := codeWidth)
      (responseWidth := responseWidth) data.graph) A

theorem algorithms_keyLaw_withIND (A : Attack data st) (flip : Bool) :
    (algorithms hN (withIND data A flip) imageOT).keyLaw =
      (algorithms hN data imageOT).keyLaw := rfl

theorem algorithms_prepare_withIND (A : Attack data st) (flip : Bool) :
    (algorithms hN (withIND data A flip) imageOT).prepare =
      (algorithms hN data imageOT).prepare := rfl

theorem algorithms_experiment_withIND (A : Attack data st) (flip : Bool) :
    (algorithms hN (withIND data A flip) imageOT).experiment =
      Average.experiments (algorithms hN data imageOT).experiment
        (encodePublic (N := N) (keyWidth := keyWidth) data.graph)
        (encodeCipher (N := N) (r := r) (codeWidth := codeWidth)
          (responseWidth := responseWidth) data.graph) A flip := by
  funext context
  exact experiment_withIND data.graph data.programs A imageOT data.correct flip context

theorem goodMass_withIND (A : Attack data st) (flip : Bool) (alpha : ℚ) :
    (freshContext (algorithms hN (withIND data A flip) imageOT).keyLaw
      (algorithms hN (withIND data A flip) imageOT).prepare).prob
      (PublicExtraction.Good (algorithms hN (withIND data A flip) imageOT).experiment alpha) =
    (freshContext (algorithms hN data imageOT).keyLaw (algorithms hN data imageOT).prepare).prob
      (PublicExtraction.Good
        (Average.experiments (algorithms hN data imageOT).experiment
          (encodePublic (N := N) (keyWidth := keyWidth) data.graph)
          (encodeCipher (N := N) (r := r) (codeWidth := codeWidth)
            (responseWidth := responseWidth) data.graph) A flip) alpha) := by
  rw [algorithms_keyLaw_withIND, algorithms_prepare_withIND, algorithms_experiment_withIND]

end Data
end NuSeal.EncodedINDClassicalNative

#print axioms NuSeal.EncodedINDClassicalNative.Data.transportAttack
#print axioms NuSeal.EncodedINDClassicalNative.Data.toOriginal_withIND
#print axioms NuSeal.EncodedINDClassicalNative.Data.algorithms_experiment_withIND
#print axioms NuSeal.EncodedINDClassicalNative.Data.goodMass_withIND
