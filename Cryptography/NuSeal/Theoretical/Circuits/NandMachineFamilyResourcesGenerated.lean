import Theoretical.Circuits.NandMachineFamilyResourcesKE
import Theoretical.Encryption.WrapperResourcesSizes

/-!
# Actual generated verifier families from graph and payload sizes

Only the source graph's wire count and payload length are assumed polynomial.
The actual generated compiler dimensions, field and magnitude widths, fixed
statement capacity, relation graph, common C_KE graph, raw-input execution
clocks, and full finite control are all bounded by proved composition.

The original generated modulus and radius are retained. Bounds on their
mathematical values do not certify the runtime of least-prime search, circuit
construction, or the whole cryptographic wrapper.
-/
set_option maxHeartbeats 4000000

namespace NuSeal.NandMachineFamilyResources
open NandArithmetic WrapperResources KEStatementEncoding Compiler

theorem parameter_coefficients_polynomiallyBounded (p : Nat → Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    PolynomiallyBounded (fun N => (p N).coefficientCount) :=
  polynomiallyBounded_of_le
    (polynomiallyBounded_mul hn (polynomiallyBounded_add hn (polynomiallyBounded_const 90)))
    (fun N => parameter_coefficient_le_quadratic (p N))

theorem parameter_radius_polynomiallyBounded (p : Nat → Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    PolynomiallyBounded (fun N => (p N).radius) :=
  polynomiallyBounded_of_le
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hn)
    (fun N => parameter_radius_le_twice_n (p N))

theorem parameter_fieldWidth_polynomiallyBounded (p : Nat → Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    PolynomiallyBounded (fun N => fieldWidth (parameterLayout (p N))) := by
  have hc := parameter_coefficients_polynomiallyBounded p hn
  have hr := parameter_radius_polynomiallyBounded p hn
  have hq : PolynomiallyBounded (fun N => (p N).q) :=
    polynomiallyBounded_of_le
      (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hn 2))
      (fun N => (parameter_prime_interval (p N)).2.le)
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hn hc) hq) hr)
      (polynomiallyBounded_const 2))
  intro N
  exact clog_two_le_self _

theorem parameter_magnitudeWidth_polynomiallyBounded (p : Nat → Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    PolynomiallyBounded (fun N => SourceEncoding.magnitudeWidth (p N).radius) :=
  polynomiallyBounded_of_le
    (polynomiallyBounded_add (parameter_radius_polynomiallyBounded p hn)
      (polynomiallyBounded_const 1))
    (fun N => clog_two_le_self ((p N).radius + 1))

section GeneratedFamily
variable (s a m payload : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hgraph : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)

include hgraph hp in
/-- All four resource bounds for the actual generated raw-relation and C_KE
machines; no layout-width, gate, execution-clock, or control-size premise. -/
theorem generated_verifier_machine_resources :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock
      (KERelationCircuit.relationCircuit (CompiledPublicStatement.fixedLayout (g N) N)
        (CompiledPublicStatement.fixedKappa (g N) N (payload N)))) ∧
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits
      (KERelationCircuit.relationCircuit (CompiledPublicStatement.fixedLayout (g N) N)
        (CompiledPublicStatement.fixedKappa (g N) N (payload N)))).length) ∧
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock
      (KESelectorCircuit.C_KE (CompiledPublicStatement.fixedLayout (g N) N)
        (CompiledPublicStatement.fixedKappa (g N) N (payload N)))) ∧
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits
      (KESelectorCircuit.C_KE (CompiledPublicStatement.fixedLayout (g N) N)
        (CompiledPublicStatement.fixedKappa (g N) N (payload N)))).length) := by
  have hn := generated_n_polynomiallyBounded s a m g hgraph
  have hc := parameter_coefficients_polynomiallyBounded _ hn
  have hf := parameter_fieldWidth_polynomiallyBounded _ hn
  have hb := parameter_magnitudeWidth_polynomiallyBounded _ hn
  have hk := generated_kappa_polynomiallyBounded s a m payload g hgraph hp
  exact ⟨raw_relation_clock_polynomiallyBounded _ _ hn hc hf hb hk,
    raw_relation_control_polynomiallyBounded _ _ hn hc hf hb hk,
    common_ke_clock_polynomiallyBounded _ _ hn hc hf hb hk,
    common_ke_control_polynomiallyBounded _ _ hn hc hf hb hk⟩

include hgraph hp in
/-- Generated raw checking with actual polynomial runs on ordinary input bits. -/
theorem generated_raw_relation_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      let p := CompiledPublicStatement.fixedLayout (g N) N
      let κ := CompiledPublicStatement.fixedKappa (g N) N (payload N)
      (ConcreteFramedVerifierTM2.controlBits (KERelationCircuit.relationCircuit p κ)).length ≤
        control.eval N ∧
      ∀ (bits : StatementBits κ) (w : KEWitnessEncoding.Witness p.coefficients p.radius),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (KERelationCircuit.relationCircuit p κ))
          (List.ofFn (KERelationCircuit.rawInputs p bits w)) (some [rawR_KE p bits w])
          (clock.eval N)) := by
  have hn := generated_n_polynomiallyBounded s a m g hgraph
  exact raw_relation_family_implementation
    (fun N => CompiledPublicStatement.fixedLayout (g N) N)
    (fun N => CompiledPublicStatement.fixedKappa (g N) N (payload N))
    hn (parameter_coefficients_polynomiallyBounded _ hn)
    (parameter_fieldWidth_polynomiallyBounded _ hn)
    (parameter_magnitudeWidth_polynomiallyBounded _ hn)
    (generated_kappa_polynomiallyBounded s a m payload g hgraph hp)

include hgraph hp in
/-- The generated original C_KE family has real polynomial raw-input runs and
full finite control from only polynomial graph-wire and payload envelopes. -/
theorem generated_common_ke_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      let p := CompiledPublicStatement.fixedLayout (g N) N
      let κ := CompiledPublicStatement.fixedKappa (g N) N (payload N)
      (ConcreteFramedVerifierTM2.controlBits (KESelectorCircuit.C_KE p κ)).length ≤ control.eval N ∧
      ∀ x : KESelectorCircuit.Bits (KESelectorCircuit.inputs κ (KESelectorCircuit.witnessLength p)),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (KESelectorCircuit.C_KE p κ)) (List.ofFn x)
          (some (List.ofFn (KESelectorCircuit.encodeOutput (KE.totalKEFunction (rawR_KE p) x))))
          (clock.eval N)) := by
  have hn := generated_n_polynomiallyBounded s a m g hgraph
  exact common_ke_family_implementation
    (fun N => CompiledPublicStatement.fixedLayout (g N) N)
    (fun N => CompiledPublicStatement.fixedKappa (g N) N (payload N))
    hn (parameter_coefficients_polynomiallyBounded _ hn)
    (parameter_fieldWidth_polynomiallyBounded _ hn)
    (parameter_magnitudeWidth_polynomiallyBounded _ hn)
    (generated_kappa_polynomiallyBounded s a m payload g hgraph hp)

end GeneratedFamily
end NuSeal.NandMachineFamilyResources
