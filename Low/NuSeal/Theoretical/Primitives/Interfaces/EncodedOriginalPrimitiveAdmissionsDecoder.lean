import Theoretical.Transfer.FiniteFamilyResourceEnvelope
import Theoretical.Primitives.EncodedKEHybridAdmissionClass
import Theoretical.Primitives.EncodedOTProgramsResources

/-! The original honest image-OT decoder is an actual bounded response-only
quantum test (the law itself remains deterministic and classical). The resource
envelope precedes every receiver choice and private receiver tape. -/
noncomputable section
namespace NuSeal.EncodedOriginalPrimitiveAdmissions
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission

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
        ((image N).fixedDecoderQuantum (selected N).1 (selected N).2).measuredResource) := by
    intro selected
    exact EncodedOTPrograms.Programs.fixedDecoderQuantum_polynomialFamily
      image (fun N => (selected N).1) (fun N => (selected N).2) hr hresponse hgates
  obtain ⟨bound, hbound⟩ := FiniteFamilyResourceEnvelope.uniform_of_every_selection
    (fun N => Bool × Bits (r N))
    (fun N selected => ((image N).fixedDecoderQuantum selected.1 selected.2).measuredResource) hfamily
  refine ⟨bound, fun N choice tape => ⟨(image N).fixedDecoderQuantum choice tape,
    hbound N (choice, tape), ?_⟩⟩
  intro response
  rw [(image N).fixedDecoderQuantum_law (hcorrect N)]
  apply FiniteRealLaw.eq_of_expect_eq
  intro test
  simp [FiniteRealLaw.expect_map, FiniteRealLaw.expect_pure]

end NuSeal.EncodedOriginalPrimitiveAdmissions

#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.imageDecoder_family
