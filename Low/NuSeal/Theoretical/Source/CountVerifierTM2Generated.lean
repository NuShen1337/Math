import Theoretical.Source.CountVerifierTM2Resources
import Theoretical.Source.CountVerifierTM2Law
import Theoretical.Circuits.NandMachineFamilyResourcesGenerated

/-!
# Original generated final-test machines at the original sample budget

The two public polynomial envelopes are source-graph wires and repeated payload
length. The inverse-polynomial threshold is fixed before N. All statement,
witness, sample, gate, actual-clock and full-control sizes are derived.
This is a post-sampling machine-family theorem, not whole-query QPT admission.
-/
namespace NuSeal.CountVerifierTM2Generated
open Compiler WrapperResources KEStatementEncoding
open NandMachineFamilyResources CountVerifierCircuit

theorem sampleCount_polynomiallyBounded (payload witness : Nat → Nat) (Ca da : Nat)
    (hCa : 0 < Ca) (hp : PolynomiallyBounded payload) (hw : PolynomiallyBounded witness) :
    PolynomiallyBounded (fun N => sampleCount N (payload N) (witness N)
      (inverseThreshold Ca da N)) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨w,hw⟩ := hw
  exact ⟨sampleEnvelope Ca da p.coefficient p.degree w.coefficient w.degree,
    fun N => sampleCount_le_monomial N _ _ _ _ _ _ _ _ hCa (hp N) (hw N)⟩

variable (s a m payload : Nat → Nat) (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
  (Ca da : Nat) (hCa : 0 < Ca)

noncomputable def samples (N : Nat) : Nat :=
  sampleCount N (payload N) (CompiledPublicData.length (g N) N) (inverseThreshold Ca da N)

include hCa

theorem samples_pos (N : Nat) : 0 < samples s a m payload g Ca da N := by
  apply CountExtractorTM2.samplesPerQuery_pos
  · exact inverseThreshold_pos Ca da N hCa
  · omega

theorem generated_samples_polynomiallyBounded (hg : PolynomiallyBounded m)
    (hp : PolynomiallyBounded payload) :
    PolynomiallyBounded (samples s a m payload g Ca da) := by
  exact sampleCount_polynomiallyBounded payload
    (fun N => CompiledPublicData.length (g N) N) Ca da hCa hp
    (generated_witness_polynomiallyBounded s a m g hg)

/-- Actual count+raw-verifier TM2 and full finite control at the original sample
schedule. No independent sample-count, parser-size, gate, clock or realization
hypothesis remains. Every raw statement and complete table is covered. -/
theorem generated_final_test_family_implementation (hg : PolynomiallyBounded m)
    (hp : PolynomiallyBounded payload) :
    ∃ clock control : Monomial, ∀ N,
      let p := CompiledPublicStatement.fixedLayout (g N) N
      let κ := CompiledPublicStatement.fixedKappa (g N) N (payload N)
      let n := samples s a m payload g Ca da N
      let hn := samples_pos s a m payload g Ca da hCa N
      (ConcreteFramedVerifierTM2.controlBits (circuit p κ n hn)).length ≤ control.eval N ∧
      ∀ (xi : StatementBits κ) (table : Samples p n),
        Nonempty (Turing.TM2OutputsInTime (CountVerifierTM2.machine p κ n hn)
          (List.ofFn (rawInputs p xi table))
          (some [rawR_KE p xi (countExtractor table)]) (clock.eval N)) := by
  have hn := generated_n_polynomiallyBounded s a m g hg
  exact CountVerifierTM2Resources.exists_polynomial_family_implementation hn
    (parameter_coefficients_polynomiallyBounded _ hn)
    (parameter_fieldWidth_polynomiallyBounded _ hn)
    (parameter_magnitudeWidth_polynomiallyBounded _ hn)
    (generated_kappa_polynomiallyBounded s a m payload g hg hp)
    (generated_samples_polynomiallyBounded s a m payload g Ca da hCa hg hp)
    (samples_pos s a m payload g Ca da hCa)

end NuSeal.CountVerifierTM2Generated
