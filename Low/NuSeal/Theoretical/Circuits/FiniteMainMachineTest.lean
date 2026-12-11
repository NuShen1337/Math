import Theoretical.Source.CountVerifierTM2Law
import Theoretical.Transfer.FiniteMain

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Actual final machines in the original finite algorithm record

These definitions replace the original deterministic count/verify stage by
observations of proved Boolean TM2 traces. Every original H and query kernel,
all KeyGen/KeySim branches and the original sample schedule remain unchanged.
This is exact distributional refinement, not a whole-wrapper runtime claim.
-/
namespace NuSeal.FiniteMain
open FiniteRealLaw
variable {N : Nat} {hN : 16 ≤ N} {s m : Nat}
  {g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m}
  {payloadLength r k fg : Nat}
  {Extra Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*}
  [Fintype Extra] [Fintype Desc] [fintypeOuterRT : Fintype OuterRT] [nonemptyOuterRT : Nonempty OuterRT]
  [Fintype OuterST] [Nonempty OuterST] [fintypeOuterK : Fintype OuterK] [Fintype Response]
  [fintypeImageST : Fintype ImageST] [nonemptyImageST : Nonempty ImageST] [fintypeImageResponse : Fintype ImageResponse] [Fintype Code]
namespace Algorithms
variable (A : Algorithms N hN g payloadLength r k fg Extra Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code)

/-- One actual raw-input count-and-verifier machine after the complete table. -/
noncomputable def machinePublicTest (a0 : ℚ) (ha : 0 < a0) :
    Test (ConcretePublicModel.Public g N Extra OuterK) :=
  CountVerifierTM2.publicTest (CompiledPublicStatement.fixedLayout g N)
    (ConcretePublicModel.statement g N payloadLength) A.prepare A.experiment A.probes
    a0 (N+2) ha (by omega)

omit fintypeOuterRT nonemptyOuterRT fintypeOuterK fintypeImageST nonemptyImageST fintypeImageResponse in
theorem machinePublicTest_eq
    [Fintype OuterRT] [Nonempty OuterRT] [Fintype OuterK] [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse] (a0 : ℚ) (ha : 0 < a0) :
    A.machinePublicTest a0 ha = A.publicTest a0 := by
  rw [machinePublicTest, CountVerifierTM2.publicTest_eq]
  have hv : (fun (pub : ConcretePublicModel.Public g N Extra OuterK) w =>
      KEStatementEncoding.rawR_KE (CompiledPublicStatement.fixedLayout g N)
        (ConcretePublicModel.statement g N payloadLength pub) w) =
      ConcretePublicModel.verify g N := by
    funext pub w
    exact ConcretePublicModel.statement_verify g N payloadLength pub w
  rw [hv]
  rfl

/-- Receiver hybrids now refer to exactly the same actual machine test. -/
theorem machineReceiverTest_eq (a0 : ℚ) (ha : 0 < a0)
    (j : Fin (CompiledPublicData.length g N)) :
    (A.recipe.receiverExperiment A.outer.first).challengeTest j (A.machinePublicTest a0 ha) =
      (A.recipe.receiverExperiment A.outer.first).challengeTest j (A.publicTest a0) := by
  rw [machinePublicTest_eq]

/-- No new cryptographic admission is assumed by changing implementation names. -/
theorem machineReceiverAdmission_iff (allowed : Test OuterK → Prop) (a0 : ℚ) (ha : 0 < a0) :
    (∀ j, allowed ((A.recipe.receiverExperiment A.outer.first).challengeTest j
      (A.machinePublicTest a0 ha))) ↔
    (∀ j, allowed ((A.recipe.receiverExperiment A.outer.first).challengeTest j (A.publicTest a0))) := by
  simp only [machineReceiverTest_eq]

/-- Rebuild retains the full original public data and OT key regeneration, but
observes the real count machine's output as its witness. -/
noncomputable def machineRebuild (a0 : ℚ) (ha : 0 < a0) (code : CompiledPublicData.Code s) :=
  (A.publicData code).bind fun data =>
    (ProductHybrid.law (uniform OuterRT) (fun _ : Fin (CompiledPublicData.length g N) =>
      A.outer.first false)).bind fun keys =>
      (CountExtractorTM2.publicExtraction A.prepare A.experiment A.probes a0 (N+2) ha
        (by omega) ((code,data),keys)).map (fun w => (data,keys,w))

omit fintypeImageST nonemptyImageST fintypeImageResponse in
theorem machineRebuild_eq
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse] (a0 : ℚ) (ha : 0 < a0) :
    A.machineRebuild a0 ha = A.rebuild a0 := by
  funext code
  simp only [machineRebuild, rebuild, PublicSourceReduction.rebuild,
    CountExtractorTM2.publicExtraction_eq]
  rfl

/-- Source iO sees exactly its original executable experiment after refinement. -/
theorem machineRebuildSourceTest_eq (a0 : ℚ) (ha : 0 < a0) :
    sourceIOTest (A.machineRebuild a0 ha)
      (PublicSourceReduction.test (ConcretePublicModel.verify g N (Extra := Extra) (Key := OuterK))) =
    sourceIOTest (A.rebuild a0)
      (PublicSourceReduction.test (ConcretePublicModel.verify g N (Extra := Extra) (Key := OuterK))) := by
  rw [machineRebuild_eq]

/-- Actual source-iO test: regenerate every public field, then run the same
machine-backed public test. No target-good event is substituted. -/
noncomputable def machineSourceTest (a0 : ℚ) (ha : 0 < a0) :
    Test (CompiledPublicData.Code s) := fun code =>
  (A.publicData code).bind fun data =>
    (ProductHybrid.law (uniform OuterRT) (fun _ : Fin (CompiledPublicData.length g N) =>
      A.outer.first false)).bind fun keys =>
      A.machinePublicTest a0 ha ((code,data),keys)

theorem machineSourceTest_eq (a0 : ℚ) (ha : 0 < a0) :
    A.machineSourceTest a0 ha = sourceIOTest (A.rebuild a0)
      (PublicSourceReduction.test (ConcretePublicModel.verify g N (Extra := Extra) (Key := OuterK))) := by
  funext code
  apply eq_of_expect_eq
  intro f
  simp only [machineSourceTest, machinePublicTest_eq, publicTest, sourceIOTest,
    rebuild, PublicSourceReduction.rebuild, PublicExtraction.test, expect_bind,
    expect_map, PublicSourceReduction.test, PublicSourceReduction.outKey]
  rfl

noncomputable def machineSourceLaw (a0 : ℚ) (ha : 0 < a0)
    (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (hash : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (mask : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :=
  regenerateView (A.sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile
    (.source sourceInstance hash mask))) (A.machineRebuild a0 ha)

theorem machineSourceLaw_eq (a0 : ℚ) (ha : 0 < a0)
    (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (hash : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (mask : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :
    A.machineSourceLaw a0 ha sourceInstance hash mask = A.sourceLaw a0 sourceInstance hash mask := by
  simp only [machineSourceLaw, sourceLaw, machineRebuild_eq]

/-- Equality of the full mask-indexed family, for higher-order law composition. -/
theorem machineSourceLaw_family_eq (a0 : ℚ) (ha : 0 < a0)
    (sourceInstance : SourcePaddingCircuit.originalInstance N) :
    A.machineSourceLaw a0 ha sourceInstance = A.sourceLaw a0 sourceInstance := by
  funext hash mask
  exact A.machineSourceLaw_eq a0 ha sourceInstance hash mask

end Algorithms
end NuSeal.FiniteMain
