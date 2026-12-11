import Theoretical.Transfer.Encoded.EncodedCommonOracleSemantics
import Theoretical.Primitives.EncodedKEEncryption
import Theoretical.Primitives.EncodedKEEncryptionCodec

/-! Exact kernel refinement, on every key and every decoder outcome. This
uses the actual original KE circuit, not a semantic encryption primitive. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw
set_option maxHeartbeats 1000000
variable {σ : Signature} {L k w keyBits known contextWidth tapeWidth : Nat}

theorem filler_eval (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (enc : Circuit σ ((1+(keyBits+known))+1) w) (i : Fin L)
    (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    (filler enc i).eval (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
      (encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context) =
      enc.eval sem (encryptionInput (decide (i.val ≠ j.val)) keys
        (if (if i.val < j.val then c1 i else c0 i) then known1 else known0)) := by
  rw [filler,Circuit.eval_comp,Circuit.eval_ofNand,FiniteRealLaw.pure_bind,
    Circuit.eval_inl,leftSemantics_sum,prepare_eval]

/-- This compositional premise is discharged by encryptionCircuit_exact at the
closed original endpoint; it is neither a correctness nor a security premise. -/
theorem conditionalController_oracleLaw (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (enc : Circuit σ ((1+(keyBits+known))+1) w) (E : KernelOrientedSampler.Experiment L (Bits w))
    (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth)
    (henc : ∀ b : Bool, enc.eval sem (encryptionInput true keys (if b then known1 else known0)) = E.enc b)
    (hdecode : decode context = E.decode) :
    (conditionalController enc).eval
      (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
      (encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context) =
      (E.oracleLaw c0 c1 j challenge).map (fun b _ => b) := by
  rw [conditionalController_eval]
  let fullSem := sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode)
  let x := encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context
  let K : Fin L → FiniteRealLaw (Bits w) := fun i => (filler enc i).eval fullSem x
  have hp : (independent K).map (insert j challenge) = E.oracleCipherLaw c0 c1 j challenge := by
    change (independent K).map (fun f i => if i.val = j.val then challenge else f i) = _
    rw [independent_map K (fun i value => if i.val = j.val then challenge else value)]
    unfold KernelOrientedSampler.Experiment.oracleCipherLaw
    congr 1
    funext i
    by_cases hi : i.val = j.val
    · simp only [hi,↓reduceIte,KernelOrientedSampler.Experiment.map_constant]
    · simp only [hi,↓reduceIte]
      have hk : K i = E.enc (if i.val < j.val then c1 i else c0 i) := by
        dsimp only [K,fullSem,x]
        rw [filler_eval]
        simpa [hi] using henc (if i.val < j.val then c1 i else c0 i)
      rw [hk]
      apply eq_of_expect_eq
      intro test
      simp only [expect_map]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind,expect_map]
  change (independent K).expect _ = _
  have hpost := congrArg (fun law : FiniteRealLaw (Fin L → Bits w) =>
      law.expect (fun ct => (E.decode ct).expect (fun d => (uniform Bool).expect (fun r =>
        test (fun _ => OrientedSampler.Experiment.orient
          (OrientedSampler.Experiment.slotBit c0 j) (OrientedSampler.Experiment.slotBit c1 j) d r))))) hp
  simpa only [expect_map,hdecode,KernelOrientedSampler.Experiment.oracleLaw,
    expect_bind,OrientedSampler.Experiment.fairBit] using hpost

/-- A total ciphertext codec changes representation only. -/
noncomputable def encodedExperiment {Cipher : Type*} [Fintype Cipher]
    (E : KernelOrientedSampler.Experiment L Cipher) (codec : Cipher ≃ Bits w) :
    KernelOrientedSampler.Experiment L (Bits w) where
  payload := E.payload
  enc b := (E.enc b).map codec
  decode cs := E.decode (fun i => codec.symm (cs i))

theorem encodedExperiment_oracleCipherLaw {Cipher : Type*} [Fintype Cipher]
    (E : KernelOrientedSampler.Experiment L Cipher) (codec : Cipher ≃ Bits w)
    (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Cipher) :
    (encodedExperiment E codec).oracleCipherLaw c0 c1 j (codec challenge) =
      (E.oracleCipherLaw c0 c1 j challenge).map (fun cs i => codec (cs i)) := by
  rw [KernelOrientedSampler.Experiment.oracleCipherLaw,KernelOrientedSampler.Experiment.oracleCipherLaw,independent_map]
  congr 1
  funext i
  by_cases h : i.val = j.val
  · simp only [h,↓reduceIte]
    apply eq_of_expect_eq
    intro test
    simp only [expect_pure,expect_map]
  · simp only [h,↓reduceIte]
    rfl

theorem encodedExperiment_oracleLaw {Cipher : Type*} [Fintype Cipher]
    (E : KernelOrientedSampler.Experiment L Cipher) (codec : Cipher ≃ Bits w)
    (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Cipher) :
    (encodedExperiment E codec).oracleLaw c0 c1 j (codec challenge) = E.oracleLaw c0 c1 j challenge := by
  apply eq_of_expect_eq
  intro test
  simp only [KernelOrientedSampler.Experiment.oracleLaw,expect_bind,expect_map,encodedExperiment_oracleCipherLaw]
  simp only [encodedExperiment,Equiv.symm_apply_apply]

theorem encodedExperiment_commonOracle {Cipher : Type*} [Fintype Cipher]
    (E : KernelOrientedSampler.Experiment L Cipher) (codec : Cipher ≃ Bits w) (challenge : Cipher) :
    (encodedExperiment E codec).commonOracle (2^k) (codec challenge) = E.commonOracle (2^k) challenge := by
  unfold KernelOrientedSampler.Experiment.commonOracle
  have h : (encodedExperiment E codec).payloadPairs = E.payloadPairs := rfl
  rw [h]
  congr 1
  funext cs
  congr 1
  funext j
  exact encodedExperiment_oracleLaw E codec cs.1 cs.2 j challenge

end NuSeal.EncodedCommonOracle
