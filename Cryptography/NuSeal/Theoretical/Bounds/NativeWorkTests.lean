import Theoretical.Bounds.NativeGapSchedule

/-! Price the original tests at the input circuit's budget. Their control
circuits still use the honest dimensions and the original confidence schedule. -/
noncomputable section
namespace NuSeal.NativeWork
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedClassicalOriginalPrograms EncodedClassicalOriginalPrimitives
open EncodedOriginalQuantumPrograms hiding Programs encryptionImplementation hImplementation
open EncodedOriginalPayload hiding Bits
open EncodedClassicalOriginalAdmission EncodedClassicalOriginalAdmissions
open EncodedReceiverChallengeOriginalContext
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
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


local notation "a" => SourceProgramSerialization.sourceFamilyLength
local notation "fg" => (fun N => NandArithmetic.Circuit.gates (EncodedOTPrograms.Programs.firstCircuit (image N)))
local notation "imageOT" => (fun N => EncodedOTPrograms.Programs.toCircuitOT (image N) (himage N))

include hm hr houterST hkey hresponse hsender hgcIO hH hfresh hW in
theorem primitive_cost : Within W (fun N => (p N).primitiveBudget) := by
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hknown := EncodedCommonOracle.Original.Resources.known_polynomiallyBounded s a m g hm
  have hwidth : PolynomiallyBounded (fun N => freshWidth (g N) N (r N)) := by
    unfold freshWidth EncodedKEEncryption.freshLength
    exact polynomiallyBounded_add (polynomiallyBounded_add hL hknown)
      (polynomiallyBounded_mul (polynomiallyBounded_add hL hknown)
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hr))
  have hfair := EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily _ hwidth
  have hsend : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).outer.senderClassical) := by
    apply ClassicalOracleBackend.polynomialFamily_of_dimensions _
      (polynomiallyBounded_add hkey (polynomiallyBounded_const 2)) houterST hresponse hsender
  have hbit := EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily (fun _ => 1)
    (polynomiallyBounded_const 1)
  have htape := EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily _
    (EncodedCommonOracle.Original.Resources.tape_polynomiallyBounded s a m g hm)
  have hmenu := EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily _
    (polynomiallyBounded_of_le
      (EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded s a m g hm)
      (fun N => WrapperResources.clog_two_le_self (payloadWidth (g N) N)))
  exact (((((((Within.of_poly hW hfair).add (Within.of_poly hW hgcIO)).add
    (Within.of_poly hW hsend)).add hfresh).add (Within.of_poly hW hbit)).add
    (Within.of_poly hW htape)).add (Within.of_poly hW hmenu)).add hH

include hm hr hk hfg houterST hkey hcode hresponse hd hsender hgcIO hH hfresh hW in
theorem endpoint_cost : ∃ q : Monomial, ∀ N,
      ConcreteKEExtraction.Admission (g N) N (payloadWidth (g N) N)
        ((p N).outer.toOT (hcorrect N)) (imageOT N)
        (fun C => (p N).toQuantum.gcIO.law (GarblingCircuit.description C))
        (InnerMatrixScheme.Generated.repeatedPayload (g N) N (OriginalAlgorithms.repeatCount N))
        (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r N) (keyWidth := keyWidth N)
          (codeWidth := codeWidth N) (responseWidth := responseWidth N) (g N) N (p N).toQuantum.rawDecode)
        (AllowedTest (Monomial.const (q.eval (W N))) N (responseWidth N))
        (fun _ => AllowedTest (Monomial.const (q.eval (W N))) N (k N))
        (AllowedTest (Monomial.const (q.eval (W N))) N (codeWidth N)) := by
  obtain ⟨cost,hcost⟩ := primitive_cost g image p hW hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  obtain ⟨shape,hshape⟩ := EncodedKEHybrid.AdmissionResources.original_family_envelope
    s a m r k fg keyWidth codeWidth responseWidth dWidth g hm hr hk hfg hkey hcode hresponse hd
    imageOT (Monomial.const 1)
  have hJ : Within W (fun N => cost.eval (W N)+1) :=
    (show Within W (fun N => cost.eval (W N)) from ⟨cost,fun _ => le_rfl⟩).add
      (Within.of_poly hW (polynomiallyBounded_const 1))
  obtain ⟨q,hq⟩ := Within.comp EncodedClassicalOriginalBackendBudget.compileBudget_polynomiallyBounded
    ((Within.of_poly hW (f := fun N => shape.eval N) ⟨shape,fun _ => le_rfl⟩).mul hJ)
  refine ⟨q,fun N pub selector state query => ?_⟩
  let x := KE.queryKnownInput (ConcretePublicModel.statement (g N) N (payloadWidth (g N) N) pub) query
  obtain ⟨hs,hi,hrc⟩ := hshape N pub state (fun _ => 1) (fun _ => by simp) pub.2 selector x
  have bounded {w : ℕ} (c : Circuit _ w 1)
      (hs : EncodedKEHybrid.AdmissionResources.sourceSize c (fun _ => 1) ≤ shape.eval N) :
      (ClassicalOracleBackend.compiledPrimitive (p N).commonImplementation c).measuredResource ≤ q.eval (W N) := by
    have hp (op) : ((p N).commonImplementation op).measuredResource ≤ cost.eval (W N) :=
      ((p N).implementation_le_primitiveBudget (Sum.inl op)).trans (hcost N)
    apply le_trans (EncodedClassicalOriginalBackendBudget.compiled_measuredResource_le_of_sum_le
      (p N).commonImplementation c (shape.eval N*(cost.eval (W N)+1)) ?_) (hq N)
    have hprice : c.program.oracleCost (fun op => ((p N).commonImplementation op).measuredResource) ≤
        c.program.oracleCost (fun _ => cost.eval (W N)*1) := EncodedClassicalOriginalBackendBudget.oracleCost_le c.program
      (fun op => ((p N).commonImplementation op).measuredResource)
      (fun _ => cost.eval (W N)*1) (by simpa using hp)
    rw [EncodedClassicalOriginalBackendBudget.oracleCost_mul c.program (fun _ => 1) _] at hprice
    unfold EncodedKEHybrid.AdmissionResources.sourceSize at hs
    rw [Nat.mul_add, Nat.mul_one]
    nlinarith only [hs,hprice, Nat.mul_le_mul_right (cost.eval (W N))
      (show c.program.oracleCost (fun _ => 1) ≤ shape.eval N by omega)]
  apply endpointAdmissible_of_measuredResources (p N) (imageOT N) (hcorrect N) _ pub state selector x
  · intro context j
    simpa only [Monomial.eval_const,senderPrimitive] using bounded
      (EncodedKEHybridAdmission.senderSource (imageOT N) pub state selector x context j) (hs context j)
  · intro j
    simpa only [Monomial.eval_const,receiverPrimitive] using bounded
      (EncodedKEHybridAdmission.receiverSource (imageOT N) pub state selector x j) (hrc _ _ j)
  · intro labels
    simpa only [Monomial.eval_const,ioPrimitive] using bounded
      (EncodedKEHybridAdmission.ioSource (imageOT N) pub state selector labels) (hi labels)

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hgcIO hH hfresh hW in
theorem source_cost_at (da : ℕ) (coef : ℕ → ℕ) (pos : ∀ n, 0 < coef n) (cost : Within W coef) : Within W (fun N => ((p N).compileSourceTest (imageOT N)
    (inverseThreshold (coef N) da N) (N+2) (inverseThreshold_pos (coef N) da N (pos N)) (by omega)).measuredResource) := by
  let T := fun N => EncodedOriginalControllerResources.circuit
    (keyWidth := keyWidth N) (codeWidth := codeWidth N)
    (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) (coef N) da (pos N)
  let C := fun N => EncodedSourceIORegeneration.sourceTest (g N) N (keyWidth N) (T N)
  let impl := fun N => sumImplementation
    (p N).sourceImplementation (p N).implementation
  obtain ⟨hcT,hgT,hcallsT⟩ := controller_budget g imageOT hW hm hr hk hfg hkey hcode hresponse hd coef da pos cost
  have hs : PolynomiallyBounded s :=
    polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hregcalls := polynomiallyBounded_add (polynomiallyBounded_const 1) hL
  have hreggates := EncodedOriginalPublicGeneration.gates_polynomiallyBounded s a m g hm
  have hc : Within W (fun N => (C N).program.constants) := by
    simpa only [C, EncodedSourceIORegeneration.sourceTest_constants] using
      (Within.of_poly hW hregcalls).add hcT
  have hg : Within W (fun N => (C N).program.gates) := by
    simpa only [C, EncodedSourceIORegeneration.sourceTest_gates,
      EncodedOriginalPublicGeneration.publicCircuit_gates] using
      (Within.of_poly hW hreggates).add hgT
  have hcalls : Within W (fun N => (C N).program.calls) := by
    simpa only [C, EncodedSourceIORegeneration.sourceTest_calls] using
      (Within.of_poly hW hregcalls).add hcallsT
  obtain ⟨q,hq⟩ := primitive_cost g image p hW hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  obtain ⟨b,hb⟩ := EncodedClassicalOriginalPrograms.Programs.sourceImplementation_family_envelope
    p hm houterRT hkey hfirst
  apply compile_at_budget impl C (Within.of_poly hW hs) (Within.const 1) hc hg hcalls (b.add q)
  intro N op
  have hh := b.eval_add q (W N)
  cases op with
  | inl op => exact ((hb N op).trans (b.eval_mono (hW N))).trans ((Nat.le_add_right _ _).trans hh)
  | inr op =>
    exact (((p N).implementation_le_primitiveBudget op).trans (hq N)).trans ((Nat.le_add_left _ _).trans hh)

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hgcIO hH hfresh hW in
theorem source_cost (Ca da : ℕ) (hCa : 0 < Ca) : Within W (fun N => ((p N).compileSourceTest (imageOT N)
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)).measuredResource) :=
  source_cost_at g image himage p hW hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender
    hgcIO hH hfresh da (fun _ => Ca) (fun _ => hCa) (Within.const Ca)

end NuSeal.NativeWork
