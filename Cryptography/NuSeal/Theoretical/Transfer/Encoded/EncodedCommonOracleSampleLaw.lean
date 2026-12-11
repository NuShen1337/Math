import Theoretical.Transfer.Encoded.EncodedCommonOracleSampleMenu
import Theoretical.Transfer.Encoded.EncodedCommonOracleLaw

/-! Complete output-law closure for the raw-tape common oracle. Concrete
original payload and encryption theorems discharge the two implementation
identities below; no correctness, payload-success, or valid-key restriction
is added. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw
set_option maxHeartbeats 1000000
variable {σ : Signature} {L k w keyBits known contextWidth tapeWidth : Nat}

 theorem sampleCommonOracle_exact (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (M : NandArithmetic.Circuit (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w)
    (E : KernelOrientedSampler.Experiment L (Bits w))
    (challenge : Bits w) (keys : Bits keyBits) (known0 known1 : Bits known)
    (context : Bits contextWidth)
    (hpayload : ∀ b : Bool, samplePayloadLaw M
      (Fin.append keys (Fin.append known0 (Fin.append known1 context))) b = E.payload b)
    (henc : ∀ b : Bool, enc.eval sem (encryptionInput true keys (if b then known1 else known0)) = E.enc b)
    (hdecode : decode context = E.decode) :
    (sampleCommonOracle M enc).eval
      (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
      (encodeSampleInput challenge keys known0 known1 context) =
      (E.commonOracle (2^k) challenge).map (fun b _ => b) := by
  rw [sampleCommonOracle_eval]
  rw [hpayload false,hpayload true,← uniform_natWord k]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind,expect_map,KernelOrientedSampler.Experiment.commonOracle,
    KernelOrientedSampler.Experiment.payloadPairs,expect_joint]
  apply expect_congr
  intro c0
  apply expect_congr
  intro c1
  apply expect_congr
  intro j
  rw [conditionalController_oracleLaw sem decode enc E c0 c1 j challenge
    keys known0 known1 context henc hdecode,expect_map]

/-- A one-bit observation recovers the original Bool-valued common oracle. -/
 theorem sampleCommonOracle_bit_exact (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (M : NandArithmetic.Circuit (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w)
    (E : KernelOrientedSampler.Experiment L (Bits w))
    (challenge : Bits w) (keys : Bits keyBits) (known0 known1 : Bits known)
    (context : Bits contextWidth)
    (hpayload : ∀ b : Bool, samplePayloadLaw M
      (Fin.append keys (Fin.append known0 (Fin.append known1 context))) b = E.payload b)
    (henc : ∀ b : Bool, enc.eval sem (encryptionInput true keys (if b then known1 else known0)) = E.enc b)
    (hdecode : decode context = E.decode) :
    ((sampleCommonOracle M enc).eval
      (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
      (encodeSampleInput challenge keys known0 known1 context)).map (fun out => out 0) =
      E.commonOracle (2^k) challenge := by
  rw [sampleCommonOracle_exact sem decode M enc E challenge keys known0 known1 context hpayload henc hdecode]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map]

end NuSeal.EncodedCommonOracle
