import Theoretical.Transfer.FiniteFamilyResourceEnvelope
import Theoretical.Transfer.Classical.EncodedClassicalOriginalAdmissionClass
import Theoretical.Transfer.Classical.EncodedClassicalOriginalBackendFamilies
import Theoretical.Primitives.EncodedOTProgramsResources

/-! The original honest image-OT decoder is an actual bounded response-only
classical NAND test. The resource
envelope precedes every receiver choice and private receiver tape. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalAdmissions
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedClassicalOriginalAdmission

/-- One finite-family maximum covers all hardwired choice/tape pairs. -/
theorem imageDecoder_family
    {r st keyWidth responseWidth : Nat → Nat}
    (image : ∀ N, EncodedOTPrograms.Programs (r N) (st N) (keyWidth N) (responseWidth N))
    (hcorrect : ∀ N, (image N).Correct)
    (hr : PolynomiallyBounded r) (hresponse : PolynomiallyBounded responseWidth)
    (hgates : PolynomiallyBounded (fun N => (image N).decoderCircuit.gates)) :
    ∃ bound : Monomial, ∀ N choice tape,
      AllowedTest bound N (responseWidth N)
        (fun response => pure (((image N).toCircuitOT (hcorrect N)).toOT.decode choice tape response)) := by
  have hfamily : ∀ selected : ∀ N, Bool × Bits (r N),
      PolynomiallyBounded (fun N =>
        ((image N).fixedDecoderClassical (selected N).1 (selected N).2).measuredResource) := by
    intro selected
    apply ClassicalOracleBackend.polynomialFamily_of_dimensions
      (fun N => (image N).fixedDecoderClassical (selected N).1 (selected N).2)
      hresponse (polynomiallyBounded_const 1) (polynomiallyBounded_const 1)
    apply polynomiallyBounded_of_le
      (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_const 3)
          (polynomiallyBounded_add (polynomiallyBounded_const 1) hr)) hgates)
    intro N
    exact (image N).fixedDecoderClassical_gates_le (selected N).1 (selected N).2
  obtain ⟨bound, hbound⟩ := FiniteFamilyResourceEnvelope.uniform_of_every_selection
    (fun N => Bool × Bits (r N))
    (fun N selected => ((image N).fixedDecoderClassical selected.1 selected.2).measuredResource) hfamily
  refine ⟨bound, fun N choice tape => ⟨(image N).fixedDecoderClassical choice tape,
    hbound N (choice, tape), ?_⟩⟩
  intro response
  rw [(image N).fixedDecoderClassical_law]
  apply FiniteRealLaw.eq_of_expect_eq
  intro test
  simp only [FiniteRealLaw.expect_map, FiniteRealLaw.expect_pure]
  rfl

end NuSeal.EncodedClassicalOriginalAdmissions

#print axioms NuSeal.EncodedClassicalOriginalAdmissions.imageDecoder_family
