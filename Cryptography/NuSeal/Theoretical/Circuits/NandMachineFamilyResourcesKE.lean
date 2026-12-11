import Theoretical.Circuits.NandMachineFamilyResources

set_option backward.isDefEq.respectTransparency false

/-!
# Concrete raw-relation and common C_KE machine-family bounds

The only size premises are polynomial public dimensions, field-bit width,
witness-magnitude width, and statement capacity. Actual gate counts, framed
execution clocks, and full finite-control descriptions are derived below.
No numerical modulus/radius bound, semantic cost premise, efficient circuit
generator, or cryptographic admissibility certificate is inferred.
-/
set_option maxRecDepth 2048

set_option maxHeartbeats 4000000

namespace NuSeal.NandMachineFamilyResources
open NandArithmetic WrapperResources KEStatementEncoding

/-- Closure for the exact explicit raw-relation gate polynomial. -/
theorem relation_gatePolynomial_polynomiallyBounded
    {rows coefficients fieldBits magnitudeBits capacity : Nat → Nat}
    (hr : PolynomiallyBounded rows) (hc : PolynomiallyBounded coefficients)
    (hf : PolynomiallyBounded fieldBits) (hm : PolynomiallyBounded magnitudeBits)
    (hk : PolynomiallyBounded capacity) :
    PolynomiallyBounded (fun N => KERelationCircuit.gatePolynomial
      (rows N) (coefficients N) (fieldBits N) (magnitudeBits N) (capacity N)) := by
  unfold KERelationCircuit.gatePolynomial
  exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 5)
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 40) hf)
    (polynomiallyBounded_const 6))) (polynomiallyBounded_mul hr (polynomiallyBounded_add
    (polynomiallyBounded_mul hc (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_const 20) hf) (polynomiallyBounded_const 3))) (polynomiallyBounded_const
    2)))) (polynomiallyBounded_mul hr (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_const 20) hf) (polynomiallyBounded_const 3)))) (polynomiallyBounded_mul
    (polynomiallyBounded_const 3) hk)) (polynomiallyBounded_const 6)) (polynomiallyBounded_mul hc
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 40) hm)
    (polynomiallyBounded_const 7)))) (polynomiallyBounded_mul hc (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_mul
    (polynomiallyBounded_const 21) hm) (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_const 2) hm) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 3))
    (polynomiallyBounded_mul (polynomiallyBounded_const 19) (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hm)
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hc)) (polynomiallyBounded_const 2))))))
    (polynomiallyBounded_mul (polynomiallyBounded_const 20) (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hm)
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hc)) (polynomiallyBounded_const 2))))
    (polynomiallyBounded_const 6)) (polynomiallyBounded_mul hr (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 4)
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_add hc (polynomiallyBounded_const 1)) (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_mul (polynomiallyBounded_const 21) hm) (polynomiallyBounded_add
    (polynomiallyBounded_add hf hm) (polynomiallyBounded_const 1))) (polynomiallyBounded_mul
    (polynomiallyBounded_const 2) (polynomiallyBounded_add hf hm))) (polynomiallyBounded_const 3))
    (polynomiallyBounded_mul (polynomiallyBounded_const 19) (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hf hm) hc) (polynomiallyBounded_const 2)))))
    (polynomiallyBounded_const 2)) (polynomiallyBounded_mul (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hf hm) hc) (polynomiallyBounded_const 2))
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 48)
    (polynomiallyBounded_add hf (polynomiallyBounded_const 1))) (polynomiallyBounded_const 2)))))
    (polynomiallyBounded_mul (polynomiallyBounded_const 40) (polynomiallyBounded_add hf
    (polynomiallyBounded_const 1)))) (polynomiallyBounded_const 4)))) (polynomiallyBounded_const 4))

/-- Closure for the exact common-selector gate polynomial, including its verifier. -/
theorem ke_gatePolynomial_polynomiallyBounded
    {rows coefficients fieldBits magnitudeBits capacity : Nat → Nat}
    (hr : PolynomiallyBounded rows) (hc : PolynomiallyBounded coefficients)
    (hf : PolynomiallyBounded fieldBits) (hm : PolynomiallyBounded magnitudeBits)
    (hk : PolynomiallyBounded capacity) :
    PolynomiallyBounded (fun N => KESelectorCircuit.gatePolynomial
      (rows N) (coefficients N) (fieldBits N) (magnitudeBits N) (capacity N)) := by
  have hrelation := relation_gatePolynomial_polynomiallyBounded hr hc hf hm hk
  unfold KESelectorCircuit.gatePolynomial
  exact (polynomiallyBounded_add (polynomiallyBounded_add hrelation (polynomiallyBounded_mul
    (polynomiallyBounded_const 9) (polynomiallyBounded_add (polynomiallyBounded_mul hc
    (polynomiallyBounded_add hm (polynomiallyBounded_const 1))) (polynomiallyBounded_const 1))))
    (polynomiallyBounded_const 13))

section LayoutFamily
variable (p : Nat → Layout) (κ : Nat → Nat)
    (hr : PolynomiallyBounded (fun N => (p N).rows))
    (hc : PolynomiallyBounded (fun N => (p N).coefficients))
    (hf : PolynomiallyBounded (fun N => fieldWidth (p N)))
    (hm : PolynomiallyBounded (fun N => SourceEncoding.magnitudeWidth (p N).radius))
    (hk : PolynomiallyBounded κ)

include hc hm in
/-- The guard and all sign/magnitude witness bits are counted. -/
theorem witnessLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => KESelectorCircuit.witnessLength (p N)) := by
  simpa only [KESelectorCircuit.witnessLength, KEWitnessEncoding.witnessLength,
    KEWitnessEncoding.payloadLength, SourceEncoding.bitLength, Nat.mul_one] using
    polynomiallyBounded_add
      (polynomiallyBounded_mul hc (polynomiallyBounded_add hm (polynomiallyBounded_const 1)))
      (polynomiallyBounded_const 1)

include hc hm hk in
/-- Statement, witness, guard, and the two relation constant slots. -/
theorem relation_inputs_polynomiallyBounded :
    PolynomiallyBounded (fun N => KERelationCircuit.inputs (p N) (κ N)) := by
  exact polynomiallyBounded_add hk (polynomiallyBounded_add
    (witnessLength_polynomiallyBounded p hc hm) (polynomiallyBounded_const 2))

include hc hm hk in
/-- The actual shared input includes the full probe and message. -/
theorem ke_inputs_polynomiallyBounded :
    PolynomiallyBounded (fun N => KESelectorCircuit.inputs (κ N)
      (KESelectorCircuit.witnessLength (p N))) := by
  have hw := witnessLength_polynomiallyBounded p hc hm
  exact polynomiallyBounded_add hw (polynomiallyBounded_add hk
    (polynomiallyBounded_add hw (polynomiallyBounded_const 1)))

include hr hc hf hm hk in
/-- Actual relation DAG size is obtained from its proved gate formula. -/
theorem relation_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (KERelationCircuit.relationCircuit (p N) (κ N)).gates) :=
  polynomiallyBounded_of_le (relation_gatePolynomial_polynomiallyBounded hr hc hf hm hk)
    (fun N => KERelationCircuit.relationCircuit_polynomial_bound (p N) (κ N))

include hr hc hf hm hk in
/-- Actual common C_KE DAG size, with exactly the included raw-relation checker. -/
theorem ke_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (KESelectorCircuit.C_KE (p N) (κ N)).gates) :=
  polynomiallyBounded_of_le (ke_gatePolynomial_polynomiallyBounded hr hc hf hm hk)
    (fun N => KESelectorCircuit.C_KE_polynomial_bound (p N) (κ N))

include hr hc hf hm hk in
/-- No leaf time hypothesis: this is the real framing-plus-interpreter clock. -/
theorem raw_relation_clock_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      NandTM2Framing.totalClock (KERelationCircuit.relationCircuit (p N) (κ N))) :=
  totalClock_polynomiallyBounded _ (relation_inputs_polynomiallyBounded p κ hc hm hk)
    (relation_gates_polynomiallyBounded p κ hr hc hf hm hk) (polynomiallyBounded_const 1)

include hr hc hf hm hk in
/-- No controller-size hypothesis: every actual control row and start label is charged. -/
theorem raw_relation_control_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (ConcreteFramedVerifierTM2.controlBits (KERelationCircuit.relationCircuit (p N) (κ N))).length) :=
  controlBits_polynomiallyBounded _ (relation_inputs_polynomiallyBounded p κ hc hm hk)
    (relation_gates_polynomiallyBounded p κ hr hc hf hm hk) (polynomiallyBounded_const 1)

include hr hc hf hm hk in
/-- The one graph used by all KE baselines and probes has an actual polynomial clock. -/
theorem common_ke_clock_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      NandTM2Framing.totalClock (KESelectorCircuit.C_KE (p N) (κ N))) :=
  totalClock_polynomiallyBounded _ (ke_inputs_polynomiallyBounded p κ hc hm hk)
    (ke_gates_polynomiallyBounded p κ hr hc hf hm hk) (polynomiallyBounded_const 2)

include hr hc hf hm hk in
/-- Full measured C_KE finite control, including every finite callback truth table. -/
theorem common_ke_control_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (ConcreteFramedVerifierTM2.controlBits (KESelectorCircuit.C_KE (p N) (κ N))).length) :=
  controlBits_polynomiallyBounded _ (ke_inputs_polynomiallyBounded p κ hc hm hk)
    (ke_gates_polynomiallyBounded p κ hr hc hf hm hk) (polynomiallyBounded_const 2)

include hr hc hf hm hk in
/-- Exact raw relation semantics with polynomial raw-input time and complete control.
Both monomials are fixed before the security index and raw contents are chosen. -/
theorem raw_relation_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (KERelationCircuit.relationCircuit (p N) (κ N))).length ≤ control.eval N ∧
      ∀ (bits : StatementBits (κ N))
        (w : KEWitnessEncoding.Witness (p N).coefficients (p N).radius),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (KERelationCircuit.relationCircuit (p N) (κ N)))
          (List.ofFn (KERelationCircuit.rawInputs (p N) bits w))
          (some [rawR_KE (p N) bits w]) (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => KERelationCircuit.relationCircuit (p N) (κ N))
    (relation_inputs_polynomiallyBounded p κ hc hm hk)
    (relation_gates_polynomiallyBounded p κ hr hc hf hm hk) (polynomiallyBounded_const 1)
  refine ⟨clock, control, fun N => ⟨(h N).1, fun bits w => ?_⟩⟩
  simpa only [List.ofFn_succ, List.ofFn_zero, KERelationCircuit.relationCircuit_eval]
    using (h N).2 (KERelationCircuit.rawInputs (p N) bits w)

include hr hc hf hm hk in
/-- The actual common C_KE family on every ordinary raw input. No free program
encoding, assumed implementation, or caller-provided execution clock appears. -/
theorem common_ke_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (KESelectorCircuit.C_KE (p N) (κ N))).length ≤ control.eval N ∧
      ∀ x : KESelectorCircuit.Bits
        (KESelectorCircuit.inputs (κ N) (KESelectorCircuit.witnessLength (p N))),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (KESelectorCircuit.C_KE (p N) (κ N)))
          (List.ofFn x)
          (some (List.ofFn (KESelectorCircuit.encodeOutput (KE.totalKEFunction (rawR_KE (p N)) x))))
          (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => KESelectorCircuit.C_KE (p N) (κ N))
    (ke_inputs_polynomiallyBounded p κ hc hm hk)
    (ke_gates_polynomiallyBounded p κ hr hc hf hm hk) (polynomiallyBounded_const 2)
  refine ⟨clock, control, fun N => ⟨(h N).1, fun x => ?_⟩⟩
  simpa only [KESelectorCircuit.C_KE_eval] using (h N).2 x

end LayoutFamily
end NuSeal.NandMachineFamilyResources
