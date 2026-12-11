import Theoretical.Primitives.GCProgramSerializationConcrete
import Theoretical.Circuits.NandMachineFamilyResourcesGenerated

/-!
# Generated original GC serializer families with derived C_KE resource bounds

Only source-graph wire count, payload length and accepted image-OT dimensions
need polynomial envelopes. The actual generated C_KE arity and gate capacity
are derived, and the exact original descriptor has actual polynomial-time TM2
runs and complete finite-control bounds on dynamic secret data.
-/
namespace NuSeal.GCProgramSerialization.Concrete
open NandArithmetic GarblingCircuit WrapperResources NandMachineFamilyResources
open Compiler KEStatementEncoding

attribute [local irreducible] generator programTemplate endpointGenerator

section Generated
variable (s a m payload r k fg : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hgraph : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k) (hf : PolynomiallyBounded fg)

include hgraph hp in
theorem generated_arity_polynomiallyBounded :
    PolynomiallyBounded (fun N => ConcreteKEExtraction.arity (g N) N (payload N)) := by
  have hw := generated_witness_polynomiallyBounded s a m g hgraph
  have hκ := generated_kappa_polynomiallyBounded s a m payload g hgraph hp
  exact polynomiallyBounded_add hw (polynomiallyBounded_add hκ
    (polynomiallyBounded_add hw (polynomiallyBounded_const 1)))

include hgraph hp in
theorem generated_capacity_polynomiallyBounded :
    PolynomiallyBounded (fun N => ConcreteKEExtraction.cap (g N) N (payload N)) := by
  have hn := generated_n_polynomiallyBounded s a m g hgraph
  have hc := parameter_coefficients_polynomiallyBounded _ hn
  have hfield := parameter_fieldWidth_polynomiallyBounded _ hn
  have hb := parameter_magnitudeWidth_polynomiallyBounded _ hn
  have hκ := generated_kappa_polynomiallyBounded s a m payload g hgraph hp
  unfold ConcreteKEExtraction.cap
  simp_rw [KESelectorCircuit.gateCapacity_polynomial]
  exact ke_gatePolynomial_polynomiallyBounded hn hc hfield hb hκ

variable {ImageST ImageResponse : Nat → Type*}
    (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))

include hgraph hp hr hk hf in
theorem generated_serializer_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (endpointGenerator (g N) N (payload N) (imageOT N)).gates) := by
  exact polynomiallyBounded_of_le
    (serializationBound_polynomiallyBounded
      (fun N => ConcreteKEExtraction.arity (g N) N (payload N)) r k fg
      (fun N => ConcreteKEExtraction.cap (g N) N (payload N))
      (generated_arity_polynomiallyBounded s a m payload g hgraph hp) hr hk hf
      (generated_capacity_polynomiallyBounded s a m payload g hgraph hp))
    (fun N => endpointGenerator_gates_le (g N) N (payload N) (imageOT N))

include hgraph hp hr hk hf in
theorem generated_serializer_clock_polynomiallyBounded :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock
      (endpointGenerator (g N) N (payload N) (imageOT N))) :=
  totalClock_polynomiallyBounded _
    (dataLength_polynomiallyBounded _ r k
      (generated_arity_polynomiallyBounded s a m payload g hgraph hp) hr hk)
    (generated_serializer_gates_polynomiallyBounded s a m payload r k fg g hgraph hp hr hk hf imageOT)
    (descriptionLength_polynomiallyBounded _ r k fg _
      (generated_arity_polynomiallyBounded s a m payload g hgraph hp) hr hk hf
      (generated_capacity_polynomiallyBounded s a m payload g hgraph hp))

include hgraph hp hr hk hf in
theorem generated_serializer_control_polynomiallyBounded :
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits
      (endpointGenerator (g N) N (payload N) (imageOT N))).length) :=
  controlBits_polynomiallyBounded _
    (dataLength_polynomiallyBounded _ r k
      (generated_arity_polynomiallyBounded s a m payload g hgraph hp) hr hk)
    (generated_serializer_gates_polynomiallyBounded s a m payload r k fg g hgraph hp hr hk hf imageOT)
    (descriptionLength_polynomiallyBounded _ r k fg _
      (generated_arity_polynomiallyBounded s a m payload g hgraph hp) hr hk hf
      (generated_capacity_polynomiallyBounded s a m payload g hgraph hp))

include hgraph hp hr hk hf in
/-- Exact original primitive endpoint, not merely a machine computing an
extensionally equivalent function. Both monomials precede all secret data. -/
theorem generated_serializer_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (endpointGenerator (g N) N (payload N) (imageOT N))).length ≤ control.eval N ∧
      ∀ branch mask images tags selected input,
        Nonempty (Turing.TM2OutputsInTime
          (endpointMachine (g N) N (payload N) (imageOT N))
          (List.ofFn (dataBits branch mask images tags selected none input))
          (some (List.ofFn (description (optionCode (imageOT N).firstCircuit
            (if branch then .image (ConcreteKEExtraction.circuit (g N) N (payload N)) mask images
            else .guard (evaluateOption (ConcreteKEExtraction.circuit (g N) N (payload N)) input)
              tags selected)))))
          (clock.eval N)) := by
  obtain ⟨clock, ht⟩ := generated_serializer_clock_polynomiallyBounded
    s a m payload r k fg g hgraph hp hr hk hf imageOT
  obtain ⟨control, hc⟩ := generated_serializer_control_polynomiallyBounded
    s a m payload r k fg g hgraph hp hr hk hf imageOT
  refine ⟨clock, control, fun N => ⟨hc N, ?_⟩⟩
  intro branch mask images tags selected input
  let h := endpointOutputs (g N) N (payload N) (imageOT N)
    branch mask images tags selected input
  exact ⟨{ toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans (ht N) }⟩

end Generated
end NuSeal.GCProgramSerialization.Concrete
