import Theoretical.Encryption.Encoded.EncodedOriginalPayloadResources
import Theoretical.Transfer.OriginalAlgorithms

/-! # Original generated M and its prescribed repetition count
The graph is fixed by the public dimensions. Each sampled original M key is
passed in the ordinary input and the output law is the existing algorithm's
literal repeatedPayload kernel, with no new law assumption.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPayload
open InnerMatrixScheme InnerMatrixEncryptionCircuit NandArithmetic FiniteRealLaw
open WrapperResources NandMachineFamilyResources

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

def generatedCircuit : Circuit
    (inputWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))
    (OriginalAlgorithms.repeatCount N * (Generated.config g N).payloadLength) :=
  repeatedCircuit (Generated.config g N) (OriginalAlgorithms.repeatCount N)

theorem generatedCircuit_law (pk : PublicKey (Generated.config g N)) (b : Bool) :
    (uniform (Bits (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))).map
      (fun tape => (generatedCircuit g N).eval
        (encodeInput (Generated.config g N) (OriginalAlgorithms.repeatCount N) pk b tape)) =
      repeatedPayloadLaw (Generated.config g N) (OriginalAlgorithms.repeatCount N) pk b :=
  repeatedCircuit_law _ (ofCompiler_fits _) _ pk b

/-- The original public Extra is the M key, including on invalid or hybrid keys. -/
theorem generatedPayload_law {Key : Type*}
    («public» : ConcretePublicModel.Public g N (Generated.Extra g N) Key) (b : Bool) :
    (uniform (Bits (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))).map
      (fun tape => (generatedCircuit g N).eval
        (encodeInput (Generated.config g N) (OriginalAlgorithms.repeatCount N) «public».1.2.2 b tape)) =
      Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N) «public» b :=
  generatedCircuit_law g N «public».1.2.2 b

/-- A fixed ordinary context selector carries the original public M key. -/
theorem generatedContext_law {Key : Type*} (contextWidth : Nat)
    (publicSelector : Fin (publicWidth (Generated.config g N)) → Fin contextWidth)
    (context : Bits contextWidth)
    («public» : ConcretePublicModel.Public g N (Generated.Extra g N) Key)
    (hpublic : context ∘ publicSelector = encodePublic (Generated.config g N) «public».1.2.2)
    (b : Bool) :
    (uniform (Bits (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))).map
      (fun tape => (contextCircuit (Generated.config g N) (OriginalAlgorithms.repeatCount N)
        contextWidth publicSelector).eval (Fin.append context (Fin.append (fun _ : Fin 1 => b) tape))) =
      Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N) «public» b :=
  contextCircuit_law _ (ofCompiler_fits _) _ _ publicSelector context «public».1.2.2 hpublic b

theorem repeatCount_polynomiallyBounded : PolynomiallyBounded OriginalAlgorithms.repeatCount := by
  have hi : PolynomiallyBounded (fun N : Nat => N) :=
    ⟨⟨1,1⟩, fun N => by simp [Monomial.eval]⟩
  unfold OriginalAlgorithms.repeatCount
  exact polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_const 16)
      (polynomiallyBounded_add hi (polynomiallyBounded_const 1)))
    (polynomiallyBounded_const 1)

/-- The actual generated compiler dimension envelope suffices for all resources. -/
theorem generated_circuit_polynomiallyBounded (s a m : Nat → Nat)
    (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hg : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => inputWidth (Generated.config (g N) N) (OriginalAlgorithms.repeatCount N)) ∧
    PolynomiallyBounded (fun N => OriginalAlgorithms.repeatCount N * (Generated.config (g N) N).payloadLength) ∧
    PolynomiallyBounded (fun N => (generatedCircuit (g N) N).gates) := by
  exact compiler_circuit_polynomiallyBounded
    (fun N => CompiledPublicData.parameters (g N) N) OriginalAlgorithms.repeatCount
    (generated_n_polynomiallyBounded s a m g hg) repeatCount_polynomiallyBounded

end NuSeal.EncodedOriginalPayload
