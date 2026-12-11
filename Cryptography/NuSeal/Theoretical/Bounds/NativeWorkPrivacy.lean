import Theoretical.Bounds.NativeWorkBudget
import Theoretical.CCA2.Source.NativeCCASourceSecurity

noncomputable section
namespace NuSeal.NativeWork
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedClassicalOriginalAdmission
open EncodedOriginalNativeIOBounds EncodedNativeIOFraming EncodedSourceIOPins UniversalNand EncodedOriginalNativeRoles

/-- Nonuniform classical equal-function iO at its own security parameter. -/
structure IOPrivacy (native : IOFamily) (role : ℕ → ℕ) (σ : ℝ) where
  gap : ℕ → ℝ
  decay : Negligible gap
  compare : ∀ lam, lam ∈ actualRoleIndices role → ∀ left right : native.Executable lam,
    vectorSize left = vectorSize right → vectorRun left = vectorRun right →
    KernelComparison (PricedTest (cap σ lam) (native.nativeCodeWidth lam)) (gap lam)
      ((native.obfuscate lam).law (codeVectorBits left)) ((native.obfuscate lam).law (codeVectorBits right))

/-- Native OT privacy. The slot is chosen before either payload or the test. -/
structure OTPrivacy (ot : OTFamily) (σ : ℝ) where
  senderGap : ℕ → ℝ
  receiverGap : ℕ → ℝ
  senderDecay : Negligible senderGap
  receiverDecay : Negligible receiverGap
  sender : ∀ lam, ActualRoleLegalIndex lam → (ot.ot lam).SenderKernelBound
    (PricedTest (cap σ lam) (ot.responseWidth lam)) (senderGap lam)
  receiver : ∀ lam, ActualRoleLegalIndex lam →
    KernelComparison (PricedTest (cap σ lam) (ot.keyWidth lam)) (receiverGap lam)
      (ot.receiverLaw lam false) (ot.receiverLaw lam true)

theorem source_frame (native : IOFamily) (role : Nat → Nat)
    {n t : Nat → Nat} (seed : ∀ N, Fin (n N))
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+t N ≤ native.nativeGates (role N))
    {σ : ℝ} (security : IOPrivacy native role σ) (N : ℕ) (legal : ActualRoleLegalIndex N)
    (bound : Monomial) (fit : bound.eval N ≤ cap σ (role N)) :
      SourceIOBound (SourcePaddingCircuit.run (ell := n N) (gates := t N)) SourcePaddingCircuit.size
        (fun code => (native.sourceProgram role seed inputFits gateFits N).law code.serialize.bits)
        (AllowedTest bound N (native.nativeCodeWidth (role N))) (security.gap (role N)) := by
  intro left right _ hequal test htest
  have h := security.compare (role N) ⟨N,legal,rfl⟩
    (sourceCode (seed N) (inputFits N) (gateFits N) left)
    (sourceCode (seed N) (inputFits N) (gateFits N) right)
    (by simp only [native_size])
    ((sourceCode_equal_functions_iff (seed N) (inputFits N) (gateFits N) left right).mpr hequal)
    test (priced_of_allowed fit htest)
  simpa only [EncodedOriginalNativeIOBounds.IOFamily.sourceProgram_law] using h

theorem gc_frame (native : IOFamily) (role : Nat → Nat)
    {a r k fg cg : Nat → Nat} (seed : ∀ N, Fin (a N*(1+r N)))
    (inputFits : ∀ N, a N*(1+r N) ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+GarblingCircuit.gateCapacity (a N) (k N) 2 (fg N) (cg N) ≤
      native.nativeGates (role N))
    {σ : ℝ} (security : IOPrivacy native role σ) (N : ℕ) (legal : ActualRoleLegalIndex N)
    (bound : Monomial) (fit : bound.eval N ≤ cap σ (role N)) :
      GarblingCircuit.NandIOBound
        (fun code : GarblingCircuit.Executable (a N) (r N) (k N) 2 (fg N) (cg N) =>
          (native.gcProgram role seed inputFits gateFits N).law (GarblingCircuit.description code))
        (AllowedTest bound N (native.nativeCodeWidth (role N))) (security.gap (role N)) := by
  intro left right _ hequal test htest
  have h := security.compare (role N) ⟨N,legal,rfl⟩
    (gcCode (seed N) (inputFits N) (gateFits N) left)
    (gcCode (seed N) (inputFits N) (gateFits N) right)
    (by simp only [native_size])
    (gcCode_gc_equal_functions (seed N) (inputFits N) (gateFits N) left right hequal)
    test (priced_of_allowed fit htest)
  change |((native.gcProgram role seed inputFits gateFits N).law (codeVectorBits left)).kernelAcceptance test -
    ((native.gcProgram role seed inputFits gateFits N).law (codeVectorBits right)).kernelAcceptance test| ≤ _
  simpa only [EncodedOriginalNativeIOBounds.IOFamily.gcProgram_law] using h


end NuSeal.NativeWork

namespace NuSeal.NativeCCA.SourceFamily
open EncodedOracleDAG FiniteRealLaw WrapperResources NativeWork
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms EncodedClassicalOriginalNativeTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

section IND
variable {stateWidth : Nat → Nat}
  (A : ∀ N, EncodedINDClassical.Adversary (publicWidth obfuscate hObfuscate evaluator ot N+0)
    (cipherWidth obfuscate hObfuscate evaluator ot N) (stateWidth N))

local notation "P" => EncodedINDClassicalNative.Family.programs obfuscate hObfuscate evaluator ot
  (EncodedINDClassicalNative.Family.fresh obfuscate hObfuscate evaluator ot A)

theorem priced_ind_security {σIO σOT : ℝ} (so : OTPrivacy ot σOT)
    (ss : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).gcRole σIO)
    (hPerfect : evaluator.Perfect) (N : ℕ) (hN : 16 ≤ N) (hlegal : ActualRoleLegalIndex N) (bound : Monomial)
    (hOT : bound.eval N ≤ cap σOT N)
    (hS : bound.eval N ≤ cap σIO ((configuration obfuscate hObfuscate evaluator ot).sourceRole N))
    (hG : bound.eval N ≤ cap σIO ((configuration obfuscate hObfuscate evaluator ot).gcRole N)) :
    let cfg := configuration obfuscate hObfuscate evaluator ot
    EncodedClassicalOriginalConditionalMain.PrimitiveSecurity hN
      (EncodedClassicalOriginalRecoveryAdmitted.originalData
        (graph obfuscate hObfuscate evaluator ot) (fun n => ot.programs (otRole n)) P
        (EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot)
        (fun n => ot.correct (otRole n)) N hN)
      (ot.image (otRole N)) bound (so.senderGap N) (so.receiverGap N) (so.senderGap N) (so.receiverGap N)
      (sg.gap (cfg.gcRole N)) (ss.gap (cfg.sourceRole N)) := by
  let io := IOFamily.standard obfuscate hObfuscate
  let cfg := configuration obfuscate hObfuscate evaluator ot
  let g := graph obfuscate hObfuscate evaluator ot
  let prog := P
  let srcProg := EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot
  have hsrcBound := source_frame io cfg.sourceRole SourceProgramSerialization.sourceFamilySeed
    cfg.sourceInputFits cfg.sourceGateFits ss N hlegal bound hS
  have hgcBound := gc_frame io cfg.gcRole
    (a := fun N => ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N))
    (r := fun N => ot.receiverTape (otRole N)) (k := fun N => ot.keyWidth (otRole N))
    (fg := fun N => (ot.programs (otRole N)).firstCircuit.gates)
    (cg := fun N => ConcreteKEExtraction.cap (g N) N (payloadWidth (g N) N))
    (fun N => EncodedSourceIOPins.originalGCSeed (g N) N (payloadWidth (g N) N) (ot.receiverTape (otRole N)))
    cfg.gcInputFits cfg.gcGateFits sg N hlegal bound hG
  let data := EncodedOriginalPrimitiveAdmissions.ReceiverInstance.mk (g N) (prog N).toQuantum
    (QuantumOracleBackend.fromClassical (srcProg N)) (ot.correct (otRole N))
  apply toOriginal_security data hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left hN])
    (ot.image (otRole N)) bound (so.senderGap N) (so.receiverGap N) (so.senderGap N) (so.receiverGap N) (sg.gap (cfg.gcRole N)) (ss.gap (cfg.sourceRole N))
  have hOS : (ot.ot N).SenderKernelBound (EncodedClassicalOriginalAdmission.AllowedTest bound N (ot.responseWidth N)) (so.senderGap N) := by
    intro key
    obtain ⟨slot,hs⟩ := so.sender N hlegal key
    exact ⟨slot, fun x y he test ht => hs x y he test (priced_of_allowed hOT ht)⟩
  have hOR : KernelComparison (EncodedClassicalOriginalAdmission.AllowedTest bound N (ot.keyWidth N)) (so.receiverGap N)
      (ot.receiverLaw N false) (ot.receiverLaw N true) := fun test ht => so.receiver N hlegal test (priced_of_allowed hOT ht)
  have hIS := TwoMessageOT.SenderKernelBound.to_deterministic (ot.ot N) _ _ hOS
  constructor
  · exact hOS
  · exact hOR
  · exact hIS
  · exact hOR
  · simpa only [data,prog,EncodedINDClassicalNative.Family.programs,
      EncodedClassicalOriginalNativeMain.programs,EncodedClassicalOriginalNativeMain.gcAlgorithms,
      EncodedClassicalOriginalPrograms.Programs.toQuantum,EncodedClassicalOriginalPrograms.Programs.toCrypto,
      EncodedOriginalClassicalCrypto.Programs.toQuantum,QuantumOracleBackend.fromClassical_law]
      using hgcBound
  · simpa only [data,srcProg,EncodedINDClassicalNative.Family.source,
      EncodedClassicalOriginalNativeMain.sourceAlgorithms,QuantumOracleBackend.fromClassical_law]
      using hsrcBound
  · have hcorrect := (EncodedOriginalNativeHonestData.honestData_correct obfuscate hObfuscate evaluator ot hPerfect N).1
    simpa only [data,srcProg,EncodedINDClassicalNative.Family.source,
      EncodedClassicalOriginalNativeMain.sourceAlgorithms,QuantumOracleBackend.fromClassical_law,
      g,EncodedOriginalNativeHonestData.honestData,EncodedOriginalNativeHonestData.Data.graph,
      EncodedOriginalNativeHonestData.Data.source,EncodedOriginalNativeMain.sourceAlgorithms] using hcorrect

end IND

variable  {ell contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (coordinate : ∀ N, Fin (ell N))

theorem priced_security {σIO σOT : ℝ} (so : OTPrivacy ot σOT)
    (ss : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).gcRole σIO)
    (hPerfect : evaluator.Perfect) (N : ℕ) (hN : 16 ≤ N) (hlegal : ActualRoleLegalIndex N) (bound : Monomial)
    (hOT : bound.eval N ≤ cap σOT N)
    (hS : bound.eval N ≤ cap σIO ((configuration obfuscate hObfuscate evaluator ot).sourceRole N))
    (hG : bound.eval N ≤ cap σIO ((configuration obfuscate hObfuscate evaluator ot).gcRole N)) :
    let cfg := configuration obfuscate hObfuscate evaluator ot
    EncodedClassicalOriginalConditionalMain.PrimitiveSecurity hN
      (recoveryData obfuscate hObfuscate evaluator ot source0 source1 coordinate N hN)
      (ot.image (otRole N)) bound (so.senderGap N) (so.receiverGap N) (so.senderGap N) (so.receiverGap N)
      (sg.gap (cfg.gcRole N)) (ss.gap (cfg.sourceRole N)) :=
  priced_ind_security obfuscate hObfuscate evaluator ot
    (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate)
    so ss sg hPerfect N hN hlegal bound hOT hS hG

end NuSeal.NativeCCA.SourceFamily
