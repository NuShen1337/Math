import Theoretical.Recovery.EncodedExactRecoveryCodec
import Theoretical.Compiler.CompilerFwdCircuitResources
import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalResources

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! An actual finite program keeps its public input, makes one recovery call,
selects the claimed point and public source/Comp fields, and executes the
already verified forward witness compiler. No attacker-dependent circuit or
semantic efficiency callback is used. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedExactRecovery
open EncodedOracleDAG FiniteRealLaw WrapperResources NandMachineFamilyResources
open EncodedOriginalPayload hiding Bits

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth tail : Nat)

def adapterWire : Fin (CompilerFwdCircuit.inputLength g N) →
    Fin (originalPublicWidth g N keyWidth+(a+tail)) :=
  Fin.addCases
    (fun i => (EncodedOriginalPublicPreprocessing.originalCompilerInputWire g N keyWidth i).castAdd (a+tail))
    (fun i : Fin a => (i.castAdd tail).natAdd (originalPublicWidth g N keyWidth))

def adapter : NandArithmetic.Circuit
    (originalPublicWidth g N keyWidth+(a+tail)) (CompiledPublicData.length g N) :=
  (CompilerFwdCircuit.witnessCircuit g N).relabel (adapterWire g N keyWidth tail)

def forwardOutput (p : OriginalPublic g N keyWidth) (out : Bits (a+tail)) :=
  CompiledPublicData.witness g N (outputPoint tail out) p.1.1 p.1.2.1

theorem adapter_eval (p : OriginalPublic g N keyWidth) (out : Bits (a+tail)) :
    (adapter g N keyWidth tail).eval (Fin.append (encodeOriginalPublic g N keyWidth p) out) =
      forwardOutput g N keyWidth tail p out := by
  rw [adapter, NandArithmetic.Circuit.eval_relabel]
  have he : Fin.append (encodeOriginalPublic g N keyWidth p) out ∘ adapterWire g N keyWidth tail =
      CompilerFwdCircuit.input g N p.1.1 p.1.2.1 (outputPoint tail out) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [adapterWire, Fin.addCases_left, Function.comp_apply, Fin.append_left,
        CompilerFwdCircuit.input] using congrFun
        (EncodedOriginalPublicPreprocessing.originalCompilerInputWire_encode g N keyWidth p) j
    · simp [adapterWire, CompilerFwdCircuit.input, outputPoint]
  rw [he, CompilerFwdCircuit.witnessCircuit_eval]
  rfl

theorem adapter_gates_le : (adapter g N keyWidth tail).gates ≤
    200000*(CompilerFwdCircuit.inputLength g N+1)^6 := by
  simpa only [adapter, NandArithmetic.Circuit.gates_relabel] using
    CompilerFwdCircuit.witnessCircuit_gates_le_input g N

abbrev recoverySignature := EncodedExtractionController.hSignature
  (originalPublicWidth g N keyWidth) (a+tail)

def recoveryCircuit : Circuit (recoverySignature g N keyWidth tail)
    (originalPublicWidth g N keyWidth) (CompiledPublicData.length g N) :=
  (Circuit.oracle ()).keepInput.comp (Circuit.ofNand (adapter g N keyWidth tail))

theorem recoveryCircuit_law
    (recover : Bits (originalPublicWidth g N keyWidth) → FiniteRealLaw (Bits (a+tail)))
    (p : OriginalPublic g N keyWidth) :
    (recoveryCircuit g N keyWidth tail).eval (fun _ => recover) (encodeOriginalPublic g N keyWidth p) =
      (recover (encodeOriginalPublic g N keyWidth p)).map (forwardOutput g N keyWidth tail p) := by
  apply eq_of_expect_eq
  intro f
  simp only [recoveryCircuit, Circuit.eval_comp, Circuit.eval_keepInput, Circuit.eval_oracle,
    Circuit.eval_ofNand, expect_bind, expect_map, expect_pure]
  apply expect_congr
  intro out
  exact congrArg f (adapter_eval g N keyWidth tail p out)

def quantumAdapter (recover : QuantumOracleBackend.Primitive (originalPublicWidth g N keyWidth) (a+tail)) :=
  QuantumOracleBackend.flatCompile (fun _ => recover) (recoveryCircuit g N keyWidth tail)

def classicalAdapter (recover : ClassicalOracleBackend.Primitive (originalPublicWidth g N keyWidth) (a+tail)) :=
  ClassicalOracleBackend.compiledPrimitive (fun _ => recover) (recoveryCircuit g N keyWidth tail)

theorem quantumAdapter_law
    (recover : QuantumOracleBackend.Primitive (originalPublicWidth g N keyWidth) (a+tail))
    (p : OriginalPublic g N keyWidth) :
    (quantumAdapter g N keyWidth tail recover).law (encodeOriginalPublic g N keyWidth p) =
      (recover.law (encodeOriginalPublic g N keyWidth p)).map (forwardOutput g N keyWidth tail p) := by
  rw [quantumAdapter, QuantumOracleBackend.flatCompile_law]
  exact recoveryCircuit_law g N keyWidth tail recover.law p

theorem classicalAdapter_law
    (recover : ClassicalOracleBackend.Primitive (originalPublicWidth g N keyWidth) (a+tail))
    (p : OriginalPublic g N keyWidth) :
    (classicalAdapter g N keyWidth tail recover).law (encodeOriginalPublic g N keyWidth p) =
      (recover.law (encodeOriginalPublic g N keyWidth p)).map (forwardOutput g N keyWidth tail p) := by
  rw [classicalAdapter, ClassicalOracleBackend.compiledPrimitive_law]
  exact recoveryCircuit_law g N keyWidth tail recover.law p

@[simp] theorem recoveryCircuit_constants : (recoveryCircuit g N keyWidth tail).program.constants = 1 := by
  simp [recoveryCircuit, Circuit.keepInput, Circuit.ofNand]
@[simp] theorem recoveryCircuit_gates : (recoveryCircuit g N keyWidth tail).program.gates =
    (CompilerFwdCircuit.witnessCircuit g N).gates := by
  simp [recoveryCircuit, adapter, Circuit.keepInput, Circuit.ofNand]
  exact NandArithmetic.Circuit.gates_relabel _ _
@[simp] theorem recoveryCircuit_calls : (recoveryCircuit g N keyWidth tail).program.calls = 1 := by
  simp [recoveryCircuit, Circuit.keepInput, Circuit.ofNand]
@[simp] theorem recoveryCircuit_cost (price : (recoverySignature g N keyWidth tail).Op → Nat) :
    (recoveryCircuit g N keyWidth tail).program.oracleCost price = price () := by
  simp [recoveryCircuit, Circuit.keepInput, Circuit.ofNand]

section Family
variable {s a m keyWidth tail : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N)) (hm : PolynomiallyBounded m)

include hm in
theorem forward_gates_polynomial :
    PolynomiallyBounded (fun N => (CompilerFwdCircuit.witnessCircuit (g N) N).gates) := by
  have ha : PolynomiallyBounded a := polynomiallyBounded_of_le hm
    (fun N => by have h := (g N).program.wire_count; omega)
  have hi := polynomiallyBounded_add
    (ConstructedPublicTestCircuit.compInput_polynomiallyBounded s a m g hm) ha
  exact polynomiallyBounded_of_le
    (polynomiallyBounded_mul (polynomiallyBounded_const 200000)
      (polynomiallyBounded_pow (polynomiallyBounded_add hi (polynomiallyBounded_const 1)) 6))
    (fun N => CompilerFwdCircuit.witnessCircuit_gates_le_input (g N) N)

include hm in
theorem quantumAdapter_polynomial
    (recover : ∀ N, QuantumOracleBackend.Primitive (originalPublicWidth (g N) N (keyWidth N)) (a N+tail N))
    (hr : QuantumOracleBackend.PolynomialFamily recover) :
    QuantumOracleBackend.PolynomialFamily (fun N => quantumAdapter (g N) N (keyWidth N) (tail N) (recover N)) := by
  apply QuantumOracleBackend.flatCompiled_polynomialFamily
    (fun N _ => recover N) (fun N => recoveryCircuit (g N) N (keyWidth N) (tail N))
  · exact polynomiallyBounded_of_le hr (fun N => (recover N).dimensions_le_measuredResource.1)
  · exact generated_witness_polynomiallyBounded s a m g hm
  · simpa only [recoveryCircuit_constants] using polynomiallyBounded_const 1
  · simpa only [recoveryCircuit_gates] using forward_gates_polynomial g hm
  · simpa only [recoveryCircuit_calls] using polynomiallyBounded_const 1
  · obtain ⟨bound, hbound⟩ := hr
    refine ⟨bound, fun N => ?_⟩
    simpa only [recoveryCircuit_cost] using hbound N

include hm in
theorem classicalAdapter_polynomial
    (recover : ∀ N, ClassicalOracleBackend.Primitive (originalPublicWidth (g N) N (keyWidth N)) (a N+tail N))
    (hr : ClassicalOracleBackend.PolynomialFamily recover) :
    ClassicalOracleBackend.PolynomialFamily (fun N => classicalAdapter (g N) N (keyWidth N) (tail N) (recover N)) := by
  apply EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily
    (fun N _ => recover N) (fun N => recoveryCircuit (g N) N (keyWidth N) (tail N))
  · exact polynomiallyBounded_of_le hr (fun N => by dsimp only [ClassicalOracleBackend.measuredResource]; omega)
  · exact generated_witness_polynomiallyBounded s a m g hm
  · simpa only [recoveryCircuit_constants] using polynomiallyBounded_const 1
  · simpa only [recoveryCircuit_gates] using forward_gates_polynomial g hm
  · obtain ⟨bound, hbound⟩ := hr
    refine ⟨bound, fun N => ?_⟩
    simpa only [recoveryCircuit_cost] using hbound N
end Family
end NuSeal.EncodedExactRecovery
