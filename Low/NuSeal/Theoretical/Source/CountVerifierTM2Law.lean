import Theoretical.Source.CountVerifierTM2
import Theoretical.Recovery.CountExtractorTM2Kernel

/-!
# Exact law of the machine-implemented final public test

The finite probability laws here are observations of the actual framed Boolean
machine after the complete table has been sampled. Equalities hold for arbitrary
correlated table/statement laws, without a good event or valid-input premise.
The public test runs H once and retains exactly the existing original query law.
This replaces deterministic count plus verification, not the sampling controller
or any quantum primitive by a claimed unit-cost kernel.
-/
set_option maxHeartbeats 4000000
namespace NuSeal.CountVerifierTM2
open CountVerifierCircuit KEStatementEncoding FiniteRealLaw

/-- Encode a joint raw-statement/table law, then observe the real machine trace. -/
noncomputable def jointMachineLaw (p : Layout) (κ n : Nat) (hn : 0 < n)
    (μ : FiniteRealLaw (StatementBits κ × Samples p n)) : FiniteRealLaw Bool :=
  (μ.map (fun a => rawInputs p a.1 a.2)).map (machineDecision p κ n hn)

theorem jointMachineLaw_eq (p : Layout) (κ n : Nat) (hn : 0 < n)
    (μ : FiniteRealLaw (StatementBits κ × Samples p n)) :
    jointMachineLaw p κ n hn μ = μ.map (fun a => rawR_KE p a.1 (countExtractor a.2)) := by
  unfold jointMachineLaw
  rw [map_map]
  apply congrArg (fun f : StatementBits κ × Samples p n → Bool => μ.map f)
  funext a
  exact machineDecision_rawInputs p hn a.1 a.2

/-- A fixed arbitrary raw statement, with any complete sample-table law. -/
noncomputable def machineLaw (p : Layout) {κ n : Nat} (hn : 0 < n)
    (xi : StatementBits κ) (μ : FiniteRealLaw (Samples p n)) : FiniteRealLaw Bool :=
  (μ.map (rawInputs p xi)).map (machineDecision p κ n hn)

theorem machineLaw_eq (p : Layout) {κ n : Nat} (hn : 0 < n)
    (xi : StatementBits κ) (μ : FiniteRealLaw (Samples p n)) :
    machineLaw p hn xi μ = (μ.map countExtractor).map (rawR_KE p xi) := by
  unfold machineLaw
  rw [map_map, map_map]
  apply congrArg (fun f : Samples p n → Bool => μ.map f)
  funext table
  exact machineDecision_rawInputs p hn xi table

/-- Deterministic point mass from the real transition trace. -/
noncomputable def machineKernel (p : Layout) {κ n : Nat} (hn : 0 < n)
    (xi : StatementBits κ) (table : Samples p n) : FiniteRealLaw Bool :=
  pure (machineDecision p κ n hn (rawInputs p xi table))

theorem machineKernel_eq (p : Layout) {κ n : Nat} (hn : 0 < n)
    (xi : StatementBits κ) (table : Samples p n) :
    machineKernel p hn xi table = pure (rawR_KE p xi (countExtractor table)) := by
  rw [machineKernel, machineDecision_rawInputs]

/-- The two original named deterministic calls are exactly one actual raw-input
machine, provided the named verifier is the existing concrete raw KE relation. -/
theorem count_verify_call_law
    {Pub Desc Cipher : Type} [Fintype Desc] [Fintype Cipher]
    {payloadLength κ n : Nat} (p : Layout)
    (P : KernelExecution.Primitives Pub Desc Cipher payloadLength (witnessLength p))
    (statementOf : Pub → StatementBits κ)
    (hver : ∀ pub w, P.verify pub w = rawR_KE p (statementOf pub) w)
    (hn : 0 < n) (pub : Pub) (table : Samples p n) :
    (P.law (.count table)).bind (fun w => P.law (.verify pub w)) =
      machineKernel p hn (statementOf pub) table := by
  change (pure (countExtractor table)).bind (fun w => pure (P.verify pub w)) = _
  rw [FiniteRealLaw.pure_bind, hver, machineKernel_eq]

/-- No independence premise is needed to replace deterministic postprocessing. -/
theorem bind_machineKernel (p : Layout) {κ n : Nat} (hn : 0 < n)
    (xi : StatementBits κ) (μ : FiniteRealLaw (Samples p n)) :
    μ.bind (machineKernel p hn xi) = (μ.map countExtractor).map (rawR_KE p xi) := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, machineKernel_eq, expect_pure, expect_map]

section PublicLaw
variable {Pub Desc Cipher : Type*} [Fintype Pub] [Fintype Desc] [Fintype Cipher]
  {payloadLength κ : Nat}

/-- After the original full query table, run the single combined raw-input TM2. -/
noncomputable def publicRun (p : Layout) (statementOf : Pub → StatementBits κ)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin (witnessLength p) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) (context : Pub × Desc) :
    FiniteRealLaw Bool :=
  machineLaw p (CountExtractorTM2.samplesPerQuery_pos payloadLength (witnessLength p) a0 kappa ha hk)
    (statementOf context.1)
    (fixedKeySamples
      (fun i => (E context).queryLaw (nextPowerOfTwo payloadLength) (probes context) (indexedKEQuery i))
      (PublicExtraction.samplesPerQuery payloadLength (witnessLength p) a0 kappa))

omit [Fintype Pub] [Fintype Desc] in
/-- Exact equality for every public context; no statistical-good event occurs. -/
theorem publicRun_eq (p : Layout) (statementOf : Pub → StatementBits κ)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin (witnessLength p) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) (context : Pub × Desc) :
    publicRun p statementOf E probes a0 kappa ha hk context =
      (PublicExtraction.run E probes a0 kappa context).map (rawR_KE p (statementOf context.1)) := by
  exact machineLaw_eq p _ _ _

/-- H is still run once, followed by the original samples and the actual final
machine. Sampling and H are not asserted to have a machine/runtime certificate. -/
noncomputable def publicTest (p : Layout) (statementOf : Pub → StatementBits κ)
    (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin (witnessLength p) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) : Test Pub := fun pub =>
  (H pub).bind (fun d => publicRun p statementOf E probes a0 kappa ha hk (pub, d))

omit [Fintype Pub] in
/-- The complete Boolean output law is the existing actual public test. This is
an exact post-sampling implementation identity, not whole-reduction QPT admission. -/
theorem publicTest_eq (p : Layout) (statementOf : Pub → StatementBits κ)
    (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin (witnessLength p) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) :
    publicTest p statementOf H E probes a0 kappa ha hk =
      PublicExtraction.test H E probes (fun pub => rawR_KE p (statementOf pub)) a0 kappa := by
  funext pub
  apply eq_of_expect_eq
  intro f
  simp only [publicTest, PublicExtraction.test, PublicExtraction.extraction,
    expect_bind, expect_map, publicRun_eq]

end PublicLaw
end NuSeal.CountVerifierTM2
