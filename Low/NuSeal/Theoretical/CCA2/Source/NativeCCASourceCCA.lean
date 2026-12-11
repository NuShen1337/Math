import Theoretical.CCA2.Source.NativeCCASourceTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! One index-only hybrid coordinate connects the actual CCA experiment to
the fixed native IND family already installed in the checked source solver.
No public-key-dependent choice or good-key conditioning is performed.
-/
namespace NuSeal.NativeCCA.SourceCCA
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {ell contextWidth stateWidth : Nat → Nat} [∀ N, NeZero (ell N)]
  (source0 : ∀ N, SamplingTwoStage.First (SourceFamily.encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (SourceFamily.encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))

def advantageAt (N : Nat) (hN : 16 ≤ N) : ℝ :=
  SourceTransport.ccaAdvantage (EncodedOriginalNativeHonestData.honestData obfuscate hObfuscate evaluator ot N)
    (ot.programs (otRole N)) (ot.correct (otRole N)) (ot.image (otRole N)) (source0 N) (source1 N) hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left hN])

def advantage (N : Nat) : ℝ :=
  if hN : 16 ≤ N then advantageAt obfuscate hObfuscate evaluator ot source0 source1 N hN else 0

def loss (N : Nat) : ℝ :=
  SourceTransport.loss (EncodedOriginalNativeHonestData.honestData obfuscate hObfuscate evaluator ot N)
    (ot.programs (otRole N)) (ot.image (otRole N)) (source0 N) (source1 N)

omit [∀ N, NeZero (ell N)] in
theorem mean_eq (coordinate : ∀ N, Fin (ell N)) (N : Nat) (hN : 16 ≤ N) :
    SourceTransport.mean (EncodedOriginalNativeHonestData.honestData obfuscate hObfuscate evaluator ot N)
      (ot.programs (otRole N)) (ot.correct (otRole N)) (ot.image (otRole N)) (source0 N) (source1 N) hN
      (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left hN])
      (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left hN]) (coordinate N) =
    SourceFamily.advantage obfuscate hObfuscate evaluator ot source0 source1 coordinate N := by
  simp only [SourceFamily.advantage,EncodedINDClassicalNative.Family.advantage,dite_eq_left hN]
  rfl

def coordinate (hPerfect : evaluator.Perfect) (N : Nat) : Fin (ell N) :=
  if hN : 16 ≤ N then Classical.choose
    (SourceTransport.cca_to_mean (EncodedOriginalNativeHonestData.honestData obfuscate hObfuscate evaluator ot N)
      (ot.programs (otRole N)) (ot.correct (otRole N)) (ot.image (otRole N)) (source0 N) (source1 N) hN
      (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left hN])
      (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left hN])
      (EncodedOriginalNativeHonestData.honestData_correct obfuscate hObfuscate evaluator ot hPerfect N))
  else ⟨0,NeZero.pos (ell N)⟩

theorem cca_to_cpa (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) :
    advantage obfuscate hObfuscate evaluator ot source0 source1 N ≤
      2*ell N*|SourceFamily.advantage obfuscate hObfuscate evaluator ot source0 source1
        (coordinate obfuscate hObfuscate evaluator ot source0 source1 hPerfect) N|+
      loss obfuscate hObfuscate evaluator ot source0 source1 N := by
  have h := Classical.choose_spec
    (SourceTransport.cca_to_mean (EncodedOriginalNativeHonestData.honestData obfuscate hObfuscate evaluator ot N)
      (ot.programs (otRole N)) (ot.correct (otRole N)) (ot.image (otRole N)) (source0 N) (source1 N) hN
      (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left hN])
      (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left hN])
      (EncodedOriginalNativeHonestData.honestData_correct obfuscate hObfuscate evaluator ot hPerfect N))
  rw [← mean_eq obfuscate hObfuscate evaluator ot source0 source1 _ N hN]
  simpa only [advantage,dite_eq_left hN,advantageAt,coordinate,loss] using h

theorem cpa_threshold (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) (beta : ℝ)
    (hgap : 2*ell N*beta+loss obfuscate hObfuscate evaluator ot source0 source1 N ≤
      advantage obfuscate hObfuscate evaluator ot source0 source1 N) :
    beta ≤ |SourceFamily.advantage obfuscate hObfuscate evaluator ot source0 source1
      (coordinate obfuscate hObfuscate evaluator ot source0 source1 hPerfect) N| := by
  have hb := cca_to_cpa obfuscate hObfuscate evaluator ot source0 source1 hPerfect N hN
  have hell : (0 : ℝ) < ell N := by exact_mod_cast NeZero.pos (ell N)
  nlinarith

theorem source_goodMass (hPerfect : evaluator.Perfect) (B exponent : Nat) (hB : 0 < B)
    (N : Nat) (hlegal : ActualRoleLegalIndex N)
    (hgap : 2*ell N*(inverseThreshold B exponent N : ℝ)+loss obfuscate hObfuscate evaluator ot source0 source1 N ≤
      advantage obfuscate hObfuscate evaluator ot source0 source1 N) :
    N ∈ EncodedClassicalOriginalInstantiatedMain.goodMassIndices obfuscate hObfuscate evaluator ot
      (EncodedINDClassicalNative.Family.prepare obfuscate hObfuscate evaluator ot)
      (SourceFamily.fresh obfuscate hObfuscate evaluator ot source0 source1
        (coordinate obfuscate hObfuscate evaluator ot source0 source1 hPerfect)) (2*B) exponent B exponent := by
  apply SourceFamily.threshold_goodMass obfuscate hObfuscate evaluator ot source0 source1 _ B exponent hB hlegal
  exact cpa_threshold obfuscate hObfuscate evaluator ot source0 source1 hPerfect N hlegal.1 _ hgap

end NuSeal.NativeCCA.SourceCCA
