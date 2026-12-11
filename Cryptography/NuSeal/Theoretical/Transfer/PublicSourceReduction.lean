import Theoretical.Recovery.PublicExtraction
import Theoretical.Source.SourcePaddingCircuitOriginal
import Theoretical.Source.SourcePaddingCircuitBridge

/-! # Actual KeyGen, public extraction, KeySim, and source-iO composition

All public regeneration is rerun from the supplied code. Source comparisons
apply to the exact executable acceptance test after one H call and full count
extraction. The final finite theorem uses the concrete original-family padding.
-/
namespace NuSeal.PublicSourceReduction
open FiniteRealLaw

abbrev Public (Code Data Key : Type*) (length : Nat) :=
  (Code × Data) × (Fin length → Key)
abbrev Output (Code Data Key : Type*) (length : Nat) :=
  Code × (Data × ((Fin length → Key) × PublicExtraction.Witness length))

variable {Code Data Key RT Desc Cipher : Type*}
  [fintypeCode : Fintype Code] [fintypeData : Fintype Data] [fintypeKey : Fintype Key] [Fintype RT] [Nonempty RT]
  [Fintype Desc] [Fintype Cipher] {ell length payloadLength : Nat}

def output (p : Public Code Data Key length) (w : PublicExtraction.Witness length) :
    Output Code Data Key length := (p.1.1, p.1.2, p.2, w)

def outKey (out : Output Code Data Key length) : Public Code Data Key length :=
  ((out.1, out.2.1), out.2.2.1)

def test (verify : Public Code Data Key length → PublicExtraction.Witness length → Bool)
    (out : Output Code Data Key length) : Bool := verify (outKey out) out.2.2.2

omit fintypeCode fintypeData fintypeKey in
@[simp] theorem test_output
    [Fintype Code] [Fintype Data] [Fintype Key]
    (verify : Public Code Data Key length → PublicExtraction.Witness length → Bool)
    (p : Public Code Data Key length) (w : PublicExtraction.Witness length) :
    test verify (output p w) = verify p w := rfl

/-- The witness is private; public fields depend only on Q and fresh data. -/
def recipe
    (pointCode : BinaryWord ell → FiniteRealLaw Code)
    (publicData : Code → FiniteRealLaw Data)
    (witness : BinaryWord ell → Code → Data → PublicExtraction.Witness length) :
    HonestKeyGen.Recipe ell length Code Data (Code × Data) where
  pointCode := pointCode
  publicData := publicData
  publish := Prod.mk
  witness := witness

noncomputable def run
    (E : Public Code Data Key length × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Public Code Data Key length × Desc → Fin length → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (context : Public Code Data Key length × Desc) :
    FiniteRealLaw (Output Code Data Key length) :=
  (PublicExtraction.run E probes a0 kappa context).map (output context.1)

/-- All metadata, zero-choice OT first messages, preparation state, query
samples and output witness are freshly generated from the challenge code. -/
noncomputable def rebuild
    (publicData : Code → FiniteRealLaw Data) (first : Bool → RT → Key)
    (H : Public Code Data Key length → FiniteRealLaw Desc)
    (E : Public Code Data Key length × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Public Code Data Key length × Desc → Fin length → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (code : Code) :
    FiniteRealLaw (Data × ((Fin length → Key) × PublicExtraction.Witness length)) :=
  (publicData code).bind fun data =>
    (ProductHybrid.law (uniform RT) (fun _ : Fin length => first false)).bind fun keys =>
      (PublicExtraction.extraction H E probes a0 kappa ((code,data),keys)).map
        (fun w => (data,keys,w))

theorem real_acceptance
    (keyLaw : FiniteRealLaw (Public Code Data Key length))
    (H : Public Code Data Key length → FiniteRealLaw Desc)
    (E : Public Code Data Key length × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Public Code Data Key length × Desc → Fin length → FiniteRealLaw Cipher)
    (verify : Public Code Data Key length → PublicExtraction.Witness length → Bool)
    (a0 : ℚ) (kappa : Nat) :
    ((freshContext keyLaw H).joint (run E probes a0 kappa)).testAcceptance
      (fun out => test verify out.2) =
      keyLaw.kernelAcceptance (PublicExtraction.test H E probes verify a0 kappa) := by
  rw [PublicExtraction.public_test_acceptance]
  simp only [testAcceptance, prob_joint, run, prob_map, test_output]

/-- Exact identity between the uniformly planted point KeySim and the
complete source-iO postprocessor; no semantic independence premise is used. -/
theorem point_acceptance
    (pointCode : BinaryWord ell → FiniteRealLaw Code)
    (publicData : Code → FiniteRealLaw Data)
    (witness : BinaryWord ell → Code → Data → PublicExtraction.Witness length)
    (first : Bool → RT → Key)
    (H : Public Code Data Key length → FiniteRealLaw Desc)
    (E : Public Code Data Key length × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Public Code Data Key length × Desc → Fin length → FiniteRealLaw Cipher)
    (verify : Public Code Data Key length → PublicExtraction.Witness length → Bool)
    (a0 : ℚ) (kappa : Nat) :
    ((uniform (BinaryWord ell)).joint (fun p =>
      regenerateView (pointCode p) (rebuild publicData first H E probes a0 kappa))).testAcceptance
        (fun out => test verify out.2) =
    ((recipe pointCode publicData witness).receiverExperiment first).simulatedKeyLaw.kernelAcceptance
      (PublicExtraction.test H E probes verify a0 kappa) := by
  rw [HonestKeyGen.Recipe.simulatedKeyLaw_eq_uniform_points]
  simp only [testAcceptance, prob, regenerateView, expect_joint, rebuild,
    expect_bind, expect_map, kernelAcceptance_eq, PublicExtraction.test,
    HonestKeyGen.Recipe.rebuildKeySim, recipe, test, outKey, indicator, id_eq]

theorem keySim_comparison_from_receiver
    (pointCode : BinaryWord ell → FiniteRealLaw Code)
    (publicData : Code → FiniteRealLaw Data)
    (witness : BinaryWord ell → Code → Data → PublicExtraction.Witness length)
    (first : Bool → RT → Key)
    (H : Public Code Data Key length → FiniteRealLaw Desc)
    (E : Public Code Data Key length × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Public Code Data Key length × Desc → Fin length → FiniteRealLaw Cipher)
    (verify : Public Code Data Key length → PublicExtraction.Witness length → Bool)
    (a0 : ℚ) (kappa : Nat) (allowed : Test Key → Prop) (rho : ℝ)
    (hreceiver : KernelComparison allowed rho
      ((uniform RT).map (first false)) ((uniform RT).map (first true)))
    (hadmissible : ∀ j : Fin length,
      allowed (((recipe pointCode publicData witness).receiverExperiment first).challengeTest j
        (PublicExtraction.test H E probes verify a0 kappa))) :
    |((freshContext ((recipe pointCode publicData witness).receiverExperiment first).realKeyLaw H).joint
        (run E probes a0 kappa)).testAcceptance (fun out => test verify out.2) -
      ((uniform (BinaryWord ell)).joint (fun p => regenerateView (pointCode p)
        (rebuild publicData first H E probes a0 kappa))).testAcceptance
          (fun out => test verify out.2)| ≤ (length : ℝ) * rho := by
  rw [real_acceptance, point_acceptance pointCode publicData witness]
  exact ((recipe pointCode publicData witness).receiverExperiment first).keySim_bound
    (PublicExtraction.test H E probes verify a0 kappa) allowed rho hreceiver hadmissible



/-- Connected finite conditional main theorem with actual original source
padding, full honest-key and zero-choice laws, executable count extraction,
primitive receiver migration, one source-iO comparison, and whole-trial
amplification. The remaining every-answer bridge is an explicit implementation
certificate, separately proved for the scalar compiler; resource admissions
remain explicit. No good-event migration or extractor-success premise occurs.
-/
theorem original_source_recovery
    (N : Nat) (hN : 16 ≤ N)
    (obfuscate : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw Code)
    (execute : Code → BinaryWord (SourcePaddingCircuit.originalLength N hN) → Bool)
    (publicData : Code → FiniteRealLaw Data)
    (witness : BinaryWord (SourcePaddingCircuit.originalLength N hN) → Code → Data →
      PublicExtraction.Witness length)
    (first : Bool → RT → Key)
    (H : Public Code Data Key length → FiniteRealLaw Desc)
    (E : Public Code Data Key length × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Public Code Data Key length × Desc → Fin length → FiniteRealLaw Cipher)
    (verify : Public Code Data Key length → PublicExtraction.Witness length → Bool)
    (extract : Code → Data → PublicExtraction.Witness length →
      BinaryWord (SourcePaddingCircuit.originalLength N hN))
    (a0 : ℚ) (kappa : Nat) (beta rho deltaSource epsilon0 : ℝ) (R : Nat)
    (allowedReceiver : Test Key → Prop) (allowedSourceIO : Test Code → Prop)
    (ha : 0 < a0) (hk : 0 < kappa)
    (hbeta : beta ≤ (orientedThreshold a0 payloadLength : ℝ) / 16)
    (hendpoints : PublicExtraction.CommonEndpoints E probes verify beta)
    (hreceiver : KernelComparison allowedReceiver rho
      ((uniform RT).map (first false)) ((uniform RT).map (first true)))
    (hio : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size obfuscate allowedSourceIO deltaSource)
    (hcorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run obfuscate execute)
    (hext : ∀ code data keys w, verify ((code,data),keys) w = true →
      execute code (extract code data w) = true)
    (hReceiverAdmission : ∀ j : Fin length,
      allowedReceiver (((recipe
        (fun p => obfuscate ((SourcePaddingCircuit.originalCompiler N hN).compile (.point p)))
        publicData witness).receiverExperiment first).challengeTest j
          (PublicExtraction.test H E probes verify a0 kappa)))
    (hSourceAdmission : allowedSourceIO
      (sourceIOTest (rebuild publicData first H E probes a0 kappa) (test verify)))
    (a : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true)
    (hepsilon : 0 < epsilon0)
    (hmass : epsilon0 ≤ (freshContext
      ((recipe
        (fun p => obfuscate ((SourcePaddingCircuit.originalCompiler N hN).compile (.point p)))
        publicData witness).receiverExperiment first).realKeyLaw H).prob
          (PublicExtraction.Good E a0))
    (hnu : (1/2 : ℝ)^kappa ≤ 1/4)
    (hloss : (length : ℝ)*rho + deltaSource ≤ epsilon0/4)
    (hR : 16 * (isolationMenuLength (SourcePaddingCircuit.originalLength N hN) : ℝ) / epsilon0 ≤ (R : ℝ)) :
    let source := fun hash mask => regenerateView
      (obfuscate ((SourcePaddingCircuit.originalCompiler N hN).compile (.source a hash mask)))
      (rebuild publicData first H E probes a0 kappa)
    2/3 < (((isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint
      (fun hash => (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint (source hash))).iid R).prob
      (fun trials => ∃ i,
        finalSourceCheck (z := (generatedSourceParameters N hN).width - 2*N^2)
          (generatedSourceParameters N hN) (SourcePaddingCircuit.matrix a)
          (SourceEncoding.decode (generatedSourceParameters N hN).radius
            (extract (trials i).2.2.1 (trials i).2.2.2.1 (trials i).2.2.2.2.2 + (trials i).2.1)) = true) := by
  let compiler := SourcePaddingCircuit.originalCompiler N hN
  let pointCode := fun p => obfuscate (compiler.compile (.point p))
  let kg := recipe pointCode publicData witness
  let rebuildAll := rebuild publicData first H E probes a0 kappa
  let outExtract := fun out : Output Code Data Key length => extract out.1 out.2.1 out.2.2.2
  apply finite_affine_original_source_recovery N hN (SourcePaddingCircuit.matrix a)
    (SourcePaddingCircuit.originalVerify N hN a) hyes
    (kg.receiverExperiment first).realKeyLaw H (run E probes a0 kappa)
    (PublicExtraction.Good E a0) (test verify)
    (fun p => regenerateView (pointCode p) rebuildAll)
    (fun hash mask => regenerateView (obfuscate (compiler.compile (.source a hash mask))) rebuildAll)
    (fun _ mask out => SourceEncoding.decode (generatedSourceParameters N hN).radius (outExtract out + mask))
    ((1/2 : ℝ)^kappa) ((length : ℝ)*rho) deltaSource epsilon0 R
  · intro context hc
    simpa only [run, prob_map, test_output] using
      PublicExtraction.run_success_on_good E probes verify a0 kappa beta ha hk hbeta hendpoints context hc
  · exact keySim_comparison_from_receiver pointCode publicData witness first H E probes verify
      a0 kappa allowedReceiver rho hreceiver hReceiverAdmission
  · intro hash mask p heq
    exact source_endpoint_from_io (SourcePaddingCircuit.originalVerify N hN)
      (SourcePaddingCircuit.originalCapacity N hN) compiler obfuscate rebuildAll (test verify)
      allowedSourceIO deltaSource hio hSourceAdmission a hash mask p heq
  · intro hash _ mask out hs ht
    apply SourceEncoding.sourceVerifier_sound
      (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale
      (SourcePaddingCircuit.matrix a)
    exact supported_source_extraction_sound (SourcePaddingCircuit.originalVerify N hN)
      (SourcePaddingCircuit.originalCapacity N hN) compiler obfuscate execute rebuildAll (test verify)
      outExtract hcorrect
      (fun code rest _ h => hext code rest.1 rest.2.1 rest.2.2 h)
      a hash mask out hs ht
  · exact hepsilon
  · exact hmass
  · exact hnu
  · exact hloss
  · exact hR

end NuSeal.PublicSourceReduction
