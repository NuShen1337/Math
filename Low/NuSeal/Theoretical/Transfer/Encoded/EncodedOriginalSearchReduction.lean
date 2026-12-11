import Theoretical.Transfer.Encoded.EncodedOriginalSearchPublicT
import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationFullKeyGen
import Theoretical.Circuits.FinalSourceMatrixTM2Output

/-! The direct search reduction of first-part §11.3. Only the actual Boolean
run-and-verify test is migrated. Uniform affine isolation and mask averaging
give exactly 3/(16 Liso) [epsilonSearch - Lw rhoR - deltaIO]_+.
There is no oriented sampler, count estimator, or useful-decoder event. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchReduction
open FiniteRealLaw EncodedOracleDAG InnerMatrixScheme
open EncodedOriginalPayload hiding Bits

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {keyWidth : Nat} {RT : Type*} [Fintype RT] [Nonempty RT]
  (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (Bits s))
  (first : Bool → RT → Bits keyWidth)
  (search : Bits (originalPublicWidth g N keyWidth) → FiniteRealLaw (CompiledPublicData.Witness g N))

noncomputable local instance extraFintype : Fintype (Generated.Extra g N) := inferInstance

def recipe := PublicSourceReduction.recipe
  (fun point => sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
  (ConcretePublicModel.publicData g N (Generated.metadata g N))
  (ConcretePublicModel.witness g N (Extra := Generated.Extra g N))

def keyLaw := ((recipe hN g sourceIO).receiverExperiment first).realKeyLaw

def success : ℝ := EncodedOriginalSearchPublicT.success g N keyWidth search (keyLaw hN g sourceIO first)

/-- The full original KeyGen, including every original M and OT tape. -/
theorem success_fullKeyGen : success hN g sourceIO first search =
    ((OriginalAlgorithms.fullKeyGen N hN g (OuterRT := RT) sourceIO).map
      (OriginalAlgorithms.publicProjection N hN g first)).kernelAcceptance
        (EncodedOriginalSearchPublicT.test g N keyWidth search) := by
  rw [OriginalAlgorithms.fullKeyGen_public]
  rfl

/-- All public fields are regenerated before a single direct-search call. -/
def rebuild (code : Bits s) :=
  (ConcretePublicModel.publicData g N (Generated.metadata g N) code).bind fun data =>
    (ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) => first false)).bind fun keys =>
      (EncodedOriginalSearchPublicT.typedSearch g N keyWidth search ((code,data),keys)).map
        (fun w => (data,keys,w))

def sourceLaw (a : SourcePaddingCircuit.originalInstance N)
    (hash : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (mask : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :=
  regenerateView (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.source a hash mask)))
    (rebuild hN g first search)

abbrev Trial := FiniteMain.Trial hN g (Extra := Generated.Extra g N) (Key := Bits keyWidth)

def trialLaw (a : SourcePaddingCircuit.originalInstance N) : FiniteRealLaw (Trial (keyWidth := keyWidth) hN g) :=
  (isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint
    (fun hash => (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
      (sourceLaw hN g sourceIO first search a hash))

theorem point_acceptance :
    ((uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint (fun point =>
      regenerateView (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
        (rebuild hN g first search))).prob
      (fun out => PublicSourceReduction.test (ConcretePublicModel.verify g N) out.2 = true) =
    ((recipe hN g sourceIO).receiverExperiment first).simulatedKeyLaw.kernelAcceptance
      (EncodedOriginalSearchPublicT.test g N keyWidth search) := by
  rw [HonestKeyGen.Recipe.simulatedKeyLaw_eq_uniform_points]
  simp only [prob, regenerateView, expect_joint, rebuild, expect_bind, expect_map,
    kernelAcceptance_eq, EncodedOriginalSearchPublicT.test,
    HonestKeyGen.Recipe.rebuildKeySim, recipe, PublicSourceReduction.recipe,
    PublicSourceReduction.test, PublicSourceReduction.outKey, indicator, id_eq, testAcceptance, prob]

variable (allowedReceiver : Test (Bits keyWidth) → Prop)
  (allowedSource : Test (Bits s) → Prop) (rho delta : ℝ)
  (hreceiver : KernelComparison allowedReceiver rho
    ((uniform RT).map (first false)) ((uniform RT).map (first true)))
  (hio : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
    (SourcePaddingCircuit.originalCompiler N hN).size sourceIO allowedSource delta)
  (hcorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run sourceIO
    (CompiledSourceRecovery.execute g))
  (hReceiverAdmission : ∀ j : Fin (CompiledPublicData.length g N),
    allowedReceiver (((recipe hN g sourceIO).receiverExperiment first).challengeTest j
      (EncodedOriginalSearchPublicT.test g N keyWidth search)))
  (hSourceAdmission : allowedSource (sourceIOTest (rebuild hN g first search)
    (PublicSourceReduction.test (ConcretePublicModel.verify g N))))

include hcorrect in
theorem supported_trial_sound (a : SourcePaddingCircuit.originalInstance N)
    (hash : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (mask : BinaryWord (SourcePaddingCircuit.originalLength N hN))
    (out : PublicSourceReduction.Output (Bits s) (ConcretePublicModel.Data g N (Generated.Extra g N))
      (Bits keyWidth) (CompiledPublicData.length g N))
    (hs : 0 < (sourceLaw hN g sourceIO first search a hash mask).weight out)
    (ht : PublicSourceReduction.test (ConcretePublicModel.verify g N) out = true) :
    FiniteMain.verifyAnswer hN a (FiniteMain.decodeTrial hN g (hash,mask,out)) = true := by
  apply finalSourceCheck_complete
  apply SourceEncoding.sourceVerifier_sound
  exact supported_source_extraction_sound (SourcePaddingCircuit.originalVerify N hN)
    (SourcePaddingCircuit.originalCapacity N hN) (SourcePaddingCircuit.originalCompiler N hN)
    sourceIO (CompiledSourceRecovery.execute g) (rebuild hN g first search)
    (PublicSourceReduction.test (ConcretePublicModel.verify g N))
    (fun out => ConcretePublicModel.extract g N out.1 out.2.1 out.2.2.2)
    hcorrect (fun code rest _ hv => ConcretePublicModel.every_answer g N ((code,rest.1),rest.2.1) rest.2.2 hv)
    a hash mask out hs ht

include hreceiver hio hcorrect hReceiverAdmission hSourceAdmission in
/-- Exact T4 trial loss, with successful short vectors separate from decoder
recovery. Every-answer extraction is already proved for this compiler. -/
theorem trial_probability (a : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) :
    3 / (16 * (isolationMenuLength (SourcePaddingCircuit.originalLength N hN) : ℝ)) *
      max 0 (success hN g sourceIO first search - (CompiledPublicData.length g N : ℝ)*rho - delta) ≤
    (trialLaw hN g sourceIO first search a).prob
      (fun trial => FiniteMain.verifyAnswer hN a (FiniteMain.decodeTrial hN g trial) = true) := by
  let test := PublicSourceReduction.test (ConcretePublicModel.verify g N
    (Extra := Generated.Extra g N) (Key := Bits keyWidth))
  let sim := (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint (fun point =>
    regenerateView (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
      (rebuild hN g first search))
  let rate := max 0 (success hN g sourceIO first search - (CompiledPublicData.length g N : ℝ)*rho - delta)
  let isolated := fun hash => isolationCount (verifierSolutions (SourcePaddingCircuit.originalVerify N hN a)) hash = 1
  have hsim : |success hN g sourceIO first search - sim.prob (fun out => test out.2 = true)| ≤
      (CompiledPublicData.length g N : ℝ)*rho := by
    rw [show sim.prob (fun out => test out.2 = true) =
      ((recipe hN g sourceIO).receiverExperiment first).simulatedKeyLaw.kernelAcceptance
        (EncodedOriginalSearchPublicT.test g N keyWidth search) from point_acceptance hN g sourceIO first search]
    exact ((recipe hN g sourceIO).receiverExperiment first).keySim_bound
      (EncodedOriginalSearchPublicT.test g N keyWidth search) allowedReceiver rho hreceiver hReceiverAdmission
  have hslice : ∀ hash, isolated hash → rate ≤
      ((uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
        (sourceLaw hN g sourceIO first search a hash)).prob
          (fun out => FiniteMain.verifyAnswer hN a (FiniteMain.decodeTrial hN g (hash,out)) = true) := by
    intro hash hi
    have hcomp := isolated_regeneration_comparison (SourcePaddingCircuit.originalVerify N hN)
      (SourcePaddingCircuit.originalCapacity N hN) (SourcePaddingCircuit.originalCompiler N hN)
      sourceIO (rebuild hN g first search) test allowedSource delta hio hSourceAdmission a hash hi
    have hmono : ((uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
        (sourceLaw hN g sourceIO first search a hash)).prob (fun out => test out.2 = true) ≤
      ((uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
        (sourceLaw hN g sourceIO first search a hash)).prob
          (fun out => FiniteMain.verifyAnswer hN a (FiniteMain.decodeTrial hN g (hash,out)) = true) := by
      apply prob_mono_on_support
      intro out hs ht
      exact supported_trial_sound hN g sourceIO first search hcorrect a hash out.1 out.2
        (joint_positive_conditional_weight _ _ _ _ hs) ht
    apply max_le
    · exact prob_nonneg _ _
    · have hs0 := (abs_le.mp hsim).2
      have hi0 := (abs_le.mp hcomp).1
      change -delta ≤ _ - sim.prob (fun out => test out.2 = true) at hi0
      change -delta ≤ ((uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
        (sourceLaw hN g sourceIO first search a hash)).prob (fun out => test out.2 = true) -
        sim.prob (fun out => test out.2 = true) at hi0
      change success hN g sourceIO first search - (CompiledPublicData.length g N : ℝ)*rho - delta ≤ _
      linarith
  have hW : (verifierSolutions (SourcePaddingCircuit.originalVerify N hN a)).Nonempty := by
    obtain ⟨w,hw⟩ := hyes
    exact ⟨w,(mem_verifierSolutions _ _).mpr hw⟩
  have hiso := affine_isolation_probability (verifierSolutions (SourcePaddingCircuit.originalVerify N hN a)) hW
  have hexpect := (isolationLaw (SourcePaddingCircuit.originalLength N hN)).good_event_expectation_lower_bound
    isolated _ rate (fun _ => prob_nonneg _ _) hslice
  rw [trialLaw, prob_joint]
  exact (mul_le_mul_of_nonneg_right hiso (le_max_left 0 _)).trans hexpect

include hreceiver hio hcorrect hReceiverAdmission hSourceAdmission in
/-- The exact first-verified returned-answer law after independent complete
trials. This proof pays no extraction failure term. -/
theorem repeated_returns (epsilon0 : ℚ) (hepsilon : 0 < epsilon0)
    (hsearch : (epsilon0 : ℝ) ≤ success hN g sourceIO first search)
    (hloss : (CompiledPublicData.length g N : ℝ)*rho + delta ≤ (epsilon0 : ℝ)/4)
    (a : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) :
    2/3 < ((trialLaw hN g sourceIO first search a).iid
      (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)).prob
        (fun trials => (FinalSourceMatrixTM2.returnedOriginal hN g a trials).isSome = true) := by
  let μ := trialLaw hN g sourceIO first search a
  let S := fun trial : Trial (keyWidth := keyWidth) hN g =>
    FiniteMain.verifyAnswer hN a (FiniteMain.decodeTrial hN g trial) = true
  let L := (isolationMenuLength (SourcePaddingCircuit.originalLength N hN) : ℝ)
  let R := FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0
  have heps : (0 : ℝ) < epsilon0 := by exact_mod_cast hepsilon
  have hL : 0 < L := by
    dsimp only [L]
    exact_mod_cast isolationMenuLength_pos (SourcePaddingCircuit.originalLength N hN)
  have hr : (epsilon0 : ℝ)/2 ≤ max 0
      (success hN g sourceIO first search - (CompiledPublicData.length g N : ℝ)*rho - delta) := by
    have := le_max_right 0 (success hN g sourceIO first search - (CompiledPublicData.length g N : ℝ)*rho - delta)
    linarith
  have ht := trial_probability hN g sourceIO first search allowedReceiver allowedSource rho delta
    hreceiver hio hcorrect hReceiverAdmission hSourceAdmission a hyes
  have hp : 3*(epsilon0 : ℝ)/(32*L) ≤ μ.prob S := by
    have hb := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 3/(16*L))
    have hid : 3/(16*L)*((epsilon0 : ℝ)/2) = 3*(epsilon0 : ℝ)/(32*L) := by ring
    rw [hid] at hb
    exact hb.trans ht
  have htail := independent_trial_tail_bound (μ.prob S) R (μ.prob_nonneg S) (μ.prob_le_one S)
    (prescribed_trial_budget _ _ L R heps hL hp
      (FiniteMain.Algorithms.repetitionCount_bound _ epsilon0))
  rw [FinalSourceMatrixTM2.returnedOriginal_probability]
  change 2/3 < (μ.iid R).prob (fun trials => ∃ i, S (trials i))
  rw [μ.iid_any_success R S]
  linarith

end NuSeal.EncodedOriginalSearchReduction

#print axioms NuSeal.EncodedOriginalSearchReduction.success_fullKeyGen
#print axioms NuSeal.EncodedOriginalSearchReduction.trial_probability
#print axioms NuSeal.EncodedOriginalSearchReduction.repeated_returns
