import Theoretical.Primitives.EncodedKEEncryptionAssembly
import Theoretical.Primitives.EncodedKEEncryptionBatch
import Theoretical.Primitives.EncodedKEEncryptionLaw
-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.EncodedKEEncryption
open NandArithmetic GarblingCircuit FiniteRealLaw
abbrev encryptionSignature (Lw known r k fg cg keyWidth codeWidth responseWidth : Nat) :=
  signature (freshLength (Lw+known) r) (gcWidth Lw known r k fg cg) keyWidth codeWidth responseWidth
def gcStage (Lw known r k fg cg keyWidth codeWidth responseWidth : Nat) :
    EncodedOracleDAG.Circuit (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
      (preparedLength Lw known r k fg cg keyWidth) (preparedLength Lw known r k fg cg keyWidth+codeWidth) :=
  callRetain (σ := encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
    .gcIO descriptorSlot (preparedSeed Lw known r k fg cg keyWidth)
def senderStage (Lw known r k fg cg keyWidth codeWidth responseWidth : Nat) :
    EncodedOracleDAG.Circuit (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
      (preparedLength Lw known r k fg cg keyWidth+codeWidth)
      ((preparedLength Lw known r k fg cg keyWidth+codeWidth)+calls Lw r*responseWidth) :=
  EncodedKEEncryptionBatch.batchWithInput
    (σ := encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth) .sender
    (fun i j => (preparedSenderSlot i j).castAdd codeWidth)
    ((preparedSeed Lw known r k fg cg keyWidth).castAdd codeWidth)
def finishWires (Lw known r k fg cg keyWidth codeWidth responseWidth : Nat) :
    Fin (ciphertextLength Lw known r codeWidth responseWidth) →
      Fin ((preparedLength Lw known r k fg cg keyWidth+codeWidth)+calls Lw r*responseWidth) :=
  Fin.append (fun i : Fin codeWidth => (i.natAdd (preparedLength Lw known r k fg cg keyWidth)).castAdd
    (calls Lw r*responseWidth))
    (Fin.append (fun i : Fin (knownWidth known r) => ((preparedKnownSlot i).castAdd codeWidth).castAdd
      (calls Lw r*responseWidth)) (fun i => i.natAdd (preparedLength Lw known r k fg cg keyWidth+codeWidth)))
def onlineCircuit (Lw known r k fg cg keyWidth codeWidth responseWidth : Nat) :
    EncodedOracleDAG.Circuit (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
      (preparedLength Lw known r k fg cg keyWidth) (ciphertextLength Lw known r codeWidth responseWidth) :=
  ((gcStage Lw known r k fg cg keyWidth codeWidth responseWidth).comp
    (senderStage Lw known r k fg cg keyWidth codeWidth responseWidth)).mapOutput
    (finishWires Lw known r k fg cg keyWidth codeWidth responseWidth)
def conditionalCircuit {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    EncodedOracleDAG.Circuit (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
      (inputLength Lw known r keyWidth) (ciphertextLength Lw known r codeWidth responseWidth) :=
  (EncodedOracleDAG.Circuit.ofNand (prepareCircuit f c)).comp
    (onlineCircuit Lw known r k fg cg keyWidth codeWidth responseWidth)
theorem finishWires_exact {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (state : Bits (preparedLength Lw known r k fg cg keyWidth)) (code : Bits codeWidth)
    (responses : Bits (calls Lw r*responseWidth)) :
    Fin.append (Fin.append state code) responses ∘ finishWires Lw known r k fg cg keyWidth codeWidth responseWidth =
      Fin.append code (Fin.append (state ∘ preparedKnownSlot) responses) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [finishWires, Function.comp_def]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [finishWires, Function.comp_def]
theorem onlineCircuit_eval {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (sem : EncodedOracleDAG.Semantics (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth))
    (state : Bits (preparedLength Lw known r k fg cg keyWidth)) :
    (onlineCircuit Lw known r k fg cg keyWidth codeWidth responseWidth).eval sem state =
      (EncodedOracleDAG.slotLaw sem .gcIO (state ∘ descriptorSlot)
        (state (preparedSeed Lw known r k fg cg keyWidth))).bind (fun code =>
      (independent (fun i : KE.Calls Lw r => EncodedOracleDAG.slotLaw sem .sender
        (state ∘ preparedSenderSlot i) (state (preparedSeed Lw known r k fg cg keyWidth)))).map
        (fun responses => Fin.append code (Fin.append (state ∘ preparedKnownSlot)
          (EncodedKEEncryptionBatch.flattenResponses responses)))) := by
  apply eq_of_expect_eq
  intro test
  simp only [onlineCircuit, EncodedOracleDAG.Circuit.eval_mapOutput, EncodedOracleDAG.Circuit.eval_comp,
    gcStage, callRetain_eval, senderStage, EncodedKEEncryptionBatch.batchWithInput_eval, expect_map, expect_bind]
  apply expect_congr
  intro code
  change Bits codeWidth at code
  dsimp only [encryptionSignature, signature]
  have ha : ∀ i : KE.Calls Lw r,
      (Fin.append state code ∘ (fun j => (preparedSenderSlot i j).castAdd codeWidth)) =
        state ∘ preparedSenderSlot i := by
    intro i; funext j; exact Fin.append_left state code _
  simp only [Fin.append_left, ha]
  apply expect_congr
  intro responses
  rw [finishWires_exact]
theorem conditionalCircuit_exact {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (gcWidth Lw known r k fg cg) → FiniteRealLaw (Bits codeWidth))
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg)
    (x : Bits (inputLength Lw known r keyWidth)) (enabled : x (seed Lw known r keyWidth) = true) :
    (conditionalCircuit f c).eval (primitiveSemantics outer gcIO) x =
      (EncodedKEEncryptionLaw.conditionalEncryptionLaw outer (first f)
        (fun p => gcIO (description (optionCode f p))) c (readKeys x) (readKnown x)
          (readMask x) (readTapes x)).map encodeCiphertext := by
  rw [conditionalCircuit, EncodedOracleDAG.Circuit.eval_comp, EncodedOracleDAG.Circuit.eval_ofNand,
    FiniteRealLaw.pure_bind, onlineCircuit_eval]
  simp only [prepareCircuit_enable, enabled, EncodedOracleDAG.slotLaw, ↓reduceIte]
  apply eq_of_expect_eq
  intro test
  simp only [EncodedKEEncryptionLaw.conditionalEncryptionLaw, expect_map, expect_bind]
  change (gcIO _).expect _ = (gcIO _).expect _
  rw [prepareCircuit_descriptor]
  apply expect_congr
  intro code
  have hs : ∀ i : KE.Calls Lw r,
      primitiveSemantics (freshWidth := freshLength (Lw+known) r) outer gcIO .sender
        ((prepareCircuit f c).eval x ∘ preparedSenderSlot i) =
      outer.senderLaw (readKeys x (KE.callCoordinates i).1)
        (KE.labelPayload (code,Garbling.labelPairs (readMask x) (readTapes x)) i) := by
    intro i
    rw [prepareCircuit_sender f c x i code, primitiveSemantics_senderInput]
  simp only [hs, EncodedKEEncryptionLaw.senderResponsesLaw, prepareCircuit_known]
  rfl
end NuSeal.EncodedKEEncryption
