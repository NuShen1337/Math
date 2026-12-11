import Theoretical.Circuits.ConstructedPublicTestCircuit
import Theoretical.Source.CountVerifierTM2Law

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Exact public-test law when Comp formatting is executed by the same machine -/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.ConstructedPublicTestCircuit
open Compiler NandArithmetic Turing FiniteRealLaw
variable {s a m : Nat} (g : EvaluatorGraph s a m) (N payload n : Nat) (hn : 0 < n)

def runOutput (x : Fin (inputLength g N n) → Bool) : Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header (inputLength g N n))
    (NandTM2Framing.suffix (circuit g N payload n hn))
    (NandTM2Framing.totalClock (circuit g N payload n hn))
    (initList (NandTM2Framing.circuitMachine (circuit g N payload n hn)) (List.ofFn x))).map
      (fun st => st.stk .output)

theorem runOutput_eq (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (samples : Table g N n) :
    runOutput g N payload n hn (rawInputs g N n code tape samples) =
      some [CompiledPublicData.verify g N code tape (countExtractor samples)] := by
  unfold runOutput
  rw [raw_run]
  rfl

def machineDecision (x : Fin (inputLength g N n) → Bool) : Bool :=
  ((runOutput g N payload n hn x).bind List.head?).getD false

theorem machineDecision_eq (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (samples : Table g N n) :
    machineDecision g N payload n hn (rawInputs g N n code tape samples) =
      CompiledPublicData.verify g N code tape (countExtractor samples) := by
  unfold machineDecision
  rw [runOutput_eq]
  rfl

attribute [local irreducible] circuit runOutput machineDecision

/-- Any joint public/table law, with no independence or good-event hypothesis. -/
theorem machineLaw_eq
    (μ : FiniteRealLaw ((Fin s → Bool) × CompiledPublicData.Tape g N × Table g N n)) :
    μ.map (fun x => machineDecision g N payload n hn (rawInputs g N n x.1 x.2.1 x.2.2)) =
      μ.map (fun x => CompiledPublicData.verify g N x.1 x.2.1 (countExtractor x.2.2)) := by
  exact congrArg μ.map (funext (fun x => machineDecision_eq g N payload n hn x.1 x.2.1 x.2.2))

end NuSeal.ConstructedPublicTestCircuit

namespace NuSeal.ConstructedPublicTest
open Compiler FiniteRealLaw
variable {s a m : Nat} (g : EvaluatorGraph s a m) (N payload : Nat)
  {Extra Key Desc Cipher : Type*} [fintypeExtra : Fintype Extra] [fintypeKey : Fintype Key] [fintypeDesc : Fintype Desc] [Fintype Cipher]

noncomputable def publicRun
    (E : ConcretePublicModel.Public g N Extra Key × Desc → KernelOrientedSampler.Experiment payload Cipher)
    (probes : ConcretePublicModel.Public g N Extra Key × Desc →
      Fin (CompiledPublicData.length g N) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa)
    (ctx : ConcretePublicModel.Public g N Extra Key × Desc) : FiniteRealLaw Bool :=
  (fixedKeySamples
    (fun i => (E ctx).queryLaw (nextPowerOfTwo payload) (probes ctx) (indexedKEQuery i))
    (PublicExtraction.samplesPerQuery payload (CompiledPublicData.length g N) a0 kappa)).map
      (fun table => ConstructedPublicTestCircuit.machineDecision g N payload _
        (CountExtractorTM2.samplesPerQuery_pos _ _ _ _ ha hk)
        (ConstructedPublicTestCircuit.rawInputs g N _ ctx.1.1.1 ctx.1.1.2.1 table))

omit fintypeExtra fintypeKey fintypeDesc in
theorem publicRun_eq
    [Fintype Extra] [Fintype Key] [Fintype Desc]
    (E : ConcretePublicModel.Public g N Extra Key × Desc → KernelOrientedSampler.Experiment payload Cipher)
    (probes : ConcretePublicModel.Public g N Extra Key × Desc →
      Fin (CompiledPublicData.length g N) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa)
    (ctx : ConcretePublicModel.Public g N Extra Key × Desc) :
    publicRun g N payload E probes a0 kappa ha hk ctx =
      (PublicExtraction.run E probes a0 kappa ctx).map (ConcretePublicModel.verify g N ctx.1) := by
  apply eq_of_expect_eq
  intro f
  simp only [publicRun, PublicExtraction.run, expect_map,
    ConstructedPublicTestCircuit.machineDecision_eq, ConcretePublicModel.verify]

noncomputable def publicTest
    (H : ConcretePublicModel.Public g N Extra Key → FiniteRealLaw Desc)
    (E : ConcretePublicModel.Public g N Extra Key × Desc → KernelOrientedSampler.Experiment payload Cipher)
    (probes : ConcretePublicModel.Public g N Extra Key × Desc →
      Fin (CompiledPublicData.length g N) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) :
    Test (ConcretePublicModel.Public g N Extra Key) := fun pub =>
  (H pub).bind (fun d => publicRun g N payload E probes a0 kappa ha hk (pub,d))

theorem publicTest_eq
    (H : ConcretePublicModel.Public g N Extra Key → FiniteRealLaw Desc)
    (E : ConcretePublicModel.Public g N Extra Key × Desc → KernelOrientedSampler.Experiment payload Cipher)
    (probes : ConcretePublicModel.Public g N Extra Key × Desc →
      Fin (CompiledPublicData.length g N) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) :
    publicTest g N payload H E probes a0 kappa ha hk =
      PublicExtraction.test H E probes (ConcretePublicModel.verify g N) a0 kappa := by
  funext pub
  apply eq_of_expect_eq
  intro f
  simp only [publicTest, PublicExtraction.test, PublicExtraction.extraction,
    expect_bind, expect_map, publicRun_eq]

end NuSeal.ConstructedPublicTest
