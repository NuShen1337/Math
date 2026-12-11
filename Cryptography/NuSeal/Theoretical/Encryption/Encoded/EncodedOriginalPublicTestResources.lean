import Theoretical.Encryption.Encoded.EncodedOriginalPublicTest
import Theoretical.Transfer.ConstructedPublicTestResources
import Theoretical.Circuits.NandMachineFamilyResources

/-! Measured resources of the same original-public-input verification graph. -/
noncomputable section
namespace NuSeal.EncodedOriginalPublicTest
open EncodedOriginalPayload WrapperResources NandMachineFamilyResources

theorem input_polynomiallyBounded (s a m keyWidth n : Nat → Nat)
    (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hk : PolynomiallyBounded keyWidth)
    (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun N => inputWidth (g N) N (keyWidth N) (n N)) := by
  have hs := polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  exact polynomiallyBounded_add (originalPublicWidth_polynomiallyBounded s a m keyWidth g hs hm hk)
    (polynomiallyBounded_mul
      (polynomiallyBounded_add (generated_witness_polynomiallyBounded s a m g hm)
        (polynomiallyBounded_const 2)) hn)

theorem gates_polynomiallyBounded (s a m payload keyWidth n : Nat → Nat)
    (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)
    (hn : PolynomiallyBounded n) (hpos : ∀ N, 0<n N) :
    PolynomiallyBounded (fun N => (circuit (g N) N (payload N) (keyWidth N) (n N) (hpos N)).gates) := by
  simpa only [circuit,NandArithmetic.Circuit.gates_relabel] using
    ConstructedPublicTestCircuit.circuit_gates_polynomiallyBounded s a m payload n g hm hp hn hpos

theorem measured_family (s a m payload keyWidth n : Nat → Nat)
    (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)
    (hk : PolynomiallyBounded keyWidth) (hn : PolynomiallyBounded n) (hpos : ∀ N, 0<n N) :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock
      (circuit (g N) N (payload N) (keyWidth N) (n N) (hpos N))) ∧
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits
      (circuit (g N) N (payload N) (keyWidth N) (n N) (hpos N))).length) := by
  have hi := input_polynomiallyBounded s a m keyWidth n g hm hk hn
  have hg := gates_polynomiallyBounded s a m payload keyWidth n g hm hp hn hpos
  exact ⟨totalClock_polynomiallyBounded _ hi hg (polynomiallyBounded_const 1),
    controlBits_polynomiallyBounded _ hi hg (polynomiallyBounded_const 1)⟩

end NuSeal.EncodedOriginalPublicTest
