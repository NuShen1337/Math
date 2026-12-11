import Theoretical.Bounds.NativeWorkTests

noncomputable section
namespace NuSeal.NativeWork
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedClassicalOriginalPrograms EncodedClassicalOriginalPrimitives EncodedClassicalOriginalReceiver
open EncodedOriginalQuantumPrograms hiding Programs encryptionImplementation hImplementation
open EncodedOriginalPayload hiding Bits
open EncodedClassicalOriginalAdmission EncodedClassicalOriginalAdmissions
open EncodedReceiverChallengeOriginalContext
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {s m r k outerRT outerST keyWidth codeWidth responseWidth dWidth imageST imageResponse : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (image : ∀ N, EncodedOTPrograms.Programs (r N) (imageST N) (k N) (imageResponse N))
  (himage : ∀ N, (image N).Correct)
  (p : ∀ N, EncodedClassicalOriginalPrograms.Programs (g N) N (r N) (k N)
    (image N).firstCircuit.gates (outerRT N) (outerST N) (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hcorrect : ∀ N, (p N).outer.Correct)
  {W : ℕ → ℕ} (hW : ∀ n, n ≤ W n)
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded (fun N => (image N).firstCircuit.gates))
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : ClassicalOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : Within W (fun N => (p N).adversary.measuredResource))
  (hfresh : Within W (fun N => (p N).fresh.measuredResource))
  (himageResponse : PolynomiallyBounded imageResponse)
  (hdecoder : PolynomiallyBounded (fun N => (image N).decoderCircuit.gates))


local notation "fg" => (fun N => NandArithmetic.Circuit.gates (EncodedOTPrograms.Programs.firstCircuit (image N)))
local notation "imageOT" => (fun N => EncodedOTPrograms.Programs.toCircuitOT (image N) (himage N))

include hm hr houterRT houterST hkey hresponse hfirst hsender hsourceIO hgcIO hH hfresh hW in
private theorem receiver_prices :
    ∃ b : Monomial, ∀ N op,
      (implementation (g N) N (SourceProgramSerialization.sourceFamilyCapacity N) (p N) (sourceIO N) op).measuredResource
        ≤ b.eval (W N) := by
  have hpoint := fairBits_polynomialFamily _ SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
  have htape := fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm)
  have hrecv : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).outer.receiverClassical) := by
    exact ClassicalOracleBackend.polynomialFamily_of_dimensions _
      (polynomiallyBounded_const 1) houterRT hkey hfirst
  obtain ⟨other,hother⟩ := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hpoint hsourceIO) htape) hrecv
  obtain ⟨body,hbody⟩ := primitive_cost g image p hW hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  refine ⟨other.add body, fun N op => ?_⟩
  have hsum := other.eval_add body (W N)
  have ho := (hother N).trans (other.eval_mono (hW N))
  dsimp only at ho
  rcases op with ((op | op) | op)
  · cases op <;> simp only [implementation, sumImplementation, contextImplementation,
      ClassicalOracleBackend.Primitive.measuredResource] <;> omega
  · simp only [implementation, sumImplementation, receiverImplementation,
      ClassicalOracleBackend.Primitive.measuredResource]
    omega
  · exact (((p N).implementation_le_primitiveBudget op).trans (hbody N)).trans ((Nat.le_add_left _ _).trans hsum)

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh hW in
private theorem selected_cost (da : ℕ) (coef : ℕ → ℕ) (pos : ∀ n, 0 < coef n) (cost : Within W coef) (j : ∀ N, Fin (CompiledPublicData.length (g N) N)) :
    Within W (fun N => (family g p sourceIO imageOT j (coef N) da (pos N) N).measuredResource) := by
  let C := fun N => EncodedOriginalQuantumReceiverFamily.contextCircuit (g N) N
    (SourceProgramSerialization.sourceFamilyCapacity N) (SourceProgramSerialization.sourceFamilySeed N)
  let T := fun N => EncodedOriginalQuantumReceiverFamily.publicT (keyWidth := keyWidth N)
    (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) (inverseThreshold (coef N) da N) (N+2)
    (inverseThreshold_pos (coef N) da N (pos N)) (by omega)
  let circuit := fun N => EncodedOriginalQuantumReceiverFamily.circuit
    (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
    (dWidth := dWidth N) (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
    (SourceProgramSerialization.sourceFamilySeed N) (imageOT N) (j N)
    (inverseThreshold (coef N) da N) (N+2) (inverseThreshold_pos (coef N) da N (pos N)) (by omega)
  let impl := fun N => implementation (g N) N (SourceProgramSerialization.sourceFamilyCapacity N) (p N) (sourceIO N)
  have hL := generated_witness_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm
  have hpoint := SourceProgramSerialization.point_generatorGates_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyLength SourceProgramSerialization.sourceFamilyCapacity
    SourceProgramSerialization.sourceFamilySeed SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyCapacity_polynomiallyBounded
  have hgC : PolynomiallyBounded (fun N => (C N).program.gates) := by
    simpa only [C, EncodedOriginalQuantumReceiverFamily.contextCircuit_gates] using polynomiallyBounded_add hpoint
      (generationCircuit_gates_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm)
  obtain ⟨hcT,hgT,hcallsT⟩ := controller_budget g imageOT hW hm hr hk hfg hkey hcode hresponse hd coef da pos cost
  have hcT' : Within W (fun N => (T N).program.constants) := by
    simpa only [T, EncodedOriginalQuantumReceiverFamily.publicT, Circuit.constants_relabel,
      EncodedOriginalControllerResources.circuit] using hcT
  have hgT' : Within W (fun N => (T N).program.gates) := by
    simpa only [T, EncodedOriginalQuantumReceiverFamily.publicT, Circuit.gates_relabel,
      EncodedOriginalControllerResources.circuit] using hgT
  have hcallsT' : Within W (fun N => (T N).program.calls) := by
    simpa only [T, EncodedOriginalQuantumReceiverFamily.publicT, Circuit.calls_relabel,
      EncodedOriginalControllerResources.circuit] using hcallsT
  have hc : Within W (fun N => (circuit N).program.constants) := by
    simpa only [circuit, EncodedOriginalQuantumReceiverFamily.circuit,
      EncodedReceiverChallenge.circuit_constants, EncodedOriginalQuantumReceiverFamily.contextCircuit_constants] using
      ((Within.of_poly hW (polynomiallyBounded_add (polynomiallyBounded_const 3)
          (polynomiallyBounded_mul (polynomiallyBounded_const 2) hL))).add hcT')
  have hg : Within W (fun N => (circuit N).program.gates) := by
    simpa only [circuit, EncodedOriginalQuantumReceiverFamily.circuit, EncodedReceiverChallenge.circuit_gates,
      C, T] using
        ((Within.of_poly hW (polynomiallyBounded_add hgC (polynomiallyBounded_mul (polynomiallyBounded_const 8) hkey))).add hgT')
  have hcalls : Within W (fun N => (circuit N).program.calls) := by
    simpa only [circuit, EncodedOriginalQuantumReceiverFamily.circuit,
      EncodedReceiverChallenge.circuit_calls, EncodedOriginalQuantumReceiverFamily.contextCircuit_calls] using
      ((Within.of_poly hW (polynomiallyBounded_add (polynomiallyBounded_const 3) hL)).add hcallsT')
  obtain ⟨q,hq⟩ := receiver_prices g image p sourceIO hW hm hr houterRT houterST hkey hresponse
    hfirst hsender hsourceIO hgcIO hH hfresh
  exact compile_at_budget impl circuit (Within.of_poly hW hkey) (Within.const 1) hc hg hcalls q hq

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  himageResponse hdecoder hW in
theorem all_tests_at (da : ℕ) (coef : ℕ → ℕ) (pos : ∀ n, 0 < coef n) (cost : Within W coef) : ∃ q : Monomial, ∀ N, Admissions (g N) (image N) (himage N) (p N)
    (sourceIO N) (hcorrect N) (Monomial.const (q.eval (W N))) (coef N) da := by
  classical
  obtain ⟨ep,hep⟩ := endpoint_cost g image himage p hcorrect hW hm hr hk hfg houterST hkey hcode hresponse hd
    hsender hgcIO hH hfresh
  obtain ⟨src,hsrc⟩ := source_cost_at g image himage p hW hm hr hk hfg houterRT houterST hkey hcode hresponse hd
    hfirst hsender hgcIO hH hfresh da coef pos cost
  let costAt := fun N (j : Fin (CompiledPublicData.length (g N) N)) =>
    (compileTest (g N) N (SourceProgramSerialization.sourceFamilyCapacity N) (p N) (sourceIO N)
      (SourceProgramSerialization.sourceFamilySeed N) (imageOT N) j
      (inverseThreshold (coef N) da N) (N+2) (inverseThreshold_pos (coef N) da N (pos N)) (by omega)).measuredResource
  have mx (N : ℕ) : ∃ j, ∀ j', costAt N j' ≤ costAt N j := by
    let : Nonempty (Fin (CompiledPublicData.length (g N) N)) := ⟨⟨0, by
      unfold CompiledPublicData.length KEWitnessEncoding.generatedWitnessLength KEWitnessEncoding.witnessLength
      omega⟩⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (costAt N) Finset.univ_nonempty
    exact ⟨j, fun j' => hj j' (Finset.mem_univ _)⟩
  choose j hj using mx
  obtain ⟨recB,hrec⟩ := selected_cost g image himage p sourceIO hW hm hr hk hfg houterRT houterST
    hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh da coef pos cost j
  obtain ⟨decB,hdec⟩ := imageDecoder_family image himage hr himageResponse hdecoder
  let q := (ep.add src).add (recB.add decB)
  refine ⟨q, fun N => ?_⟩
  have hsum : ep.eval (W N)+src.eval (W N)+recB.eval (W N)+decB.eval (W N) ≤ q.eval (W N) := by
    have h₁ := ep.eval_add src (W N)
    have h₂ := recB.eval_add decB (W N)
    have h₃ := (ep.add src).eval_add (recB.add decB) (W N)
    dsimp [q]; omega
  let b := Monomial.const (q.eval (W N))
  have bigger : (Monomial.const (ep.eval (W N))).eval N ≤ b.eval N := by simp [b]; omega
  constructor
  · intro pub selector state query
    have h := hep N pub selector state query
    exact ⟨fun a j => AllowedTest.mono bigger (h.sender a j), fun j => AllowedTest.mono bigger (h.receiver j),
      fun mask sel => AllowedTest.mono bigger (h.io mask sel)⟩
  · intro hN
    apply toOriginal_admission (g N) (p N) (sourceIO N) (hcorrect N) hN _ _
      (SourceProgramSerialization.sourceFamilySeed N) rfl (imageOT N) b (coef N) da (pos N)
    intro i
    have h₁ := hj N i
    have h₂ : costAt N (j N) ≤ recB.eval (W N) := hrec N
    apply (h₁.trans h₂).trans
    simp only [b, Monomial.eval_const]
    omega
  · refine ⟨(p N).compileSourceTest (imageOT N) (inverseThreshold (coef N) da N) (N+2)
      (inverseThreshold_pos (coef N) da N (pos N)) (by omega), ?_, ?_⟩
    · exact (hsrc N).trans (by simp; omega)
    · intro code
      rw [Programs.compileSourceTest_law_eq _ _ (hcorrect N)]
      exact (p N).toQuantum.compileSourceTest_law (imageOT N) (hcorrect N)
        (inverseThreshold (coef N) da N) (N+2) (inverseThreshold_pos (coef N) da N (pos N)) (by omega) code
  · intro choice tape
    apply AllowedTest.mono (large := b) _ (hdec N choice tape)
    exact (decB.eval_mono (hW N)).trans (by simp [b]; omega)

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  himageResponse hdecoder hW in
theorem all_tests (Ca da : ℕ) (hCa : 0 < Ca) : ∃ q : Monomial, ∀ N, Admissions (g N) (image N) (himage N) (p N)
    (sourceIO N) (hcorrect N) (Monomial.const (q.eval (W N))) Ca da :=
  all_tests_at g image himage p sourceIO hcorrect hW hm hr hk hfg houterRT houterST hkey hcode hresponse hd
    hfirst hsender hsourceIO hgcIO hH hfresh himageResponse hdecoder da (fun _ => Ca) (fun _ => hCa) (Within.const Ca)

end NuSeal.NativeWork
