import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationResources

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Complete original P layout, with genuine outer-OT first messages as inputs

The outer primitive supplies its actual first-message array. This final adapter
only copies those bits beside the generated code, compiler tape and M public key.
It neither replaces the primitive nor changes any original full-KeyGen law.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPublicGeneration
open InnerMatrixScheme EncodedOriginalPayload CompilerCompCircuit CompilerCompAssembly
open FiniteRealLaw NandArithmetic WrapperResources NandMachineFamilyResources

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)

def publicInputWidth : Nat := sourceIOInputWidth g N+CompiledPublicData.length g N*keyWidth

def publicOutputCast : Fin (originalPublicWidth g N keyWidth) →
    Fin (outputLength g N+CompiledPublicData.length g N*keyWidth) :=
  Fin.cast (by
    change s+(CompiledPublicData.tapeLength g N+
      (publicWidth (Generated.config g N)+CompiledPublicData.length g N*keyWidth)) =
      (s+CompiledPublicData.tapeLength g N+publicWidth (Generated.config g N))+
        CompiledPublicData.length g N*keyWidth
    omega)

/-- The only new operations are copying and reassociating existing bit blocks. -/
def publicCircuit : Circuit (publicInputWidth g N keyWidth) (originalPublicWidth g N keyWidth) :=
  (((sourceIOCircuit g N).relabel (fun i => i.castAdd (CompiledPublicData.length g N*keyWidth))).fanout
    (Circuit.select (fun i => i.natAdd (sourceIOInputWidth g N)))).mapOutput (publicOutputCast g N keyWidth)

theorem outputBits_with_outer (code : Bits s)
    (data : ConcretePublicModel.Data g N (Generated.Extra g N))
    (keys : Fin (CompiledPublicData.length g N) → Bits keyWidth) :
    Fin.append (outputBits g N code data) (flattenBlocks keys) ∘ publicOutputCast g N keyWidth =
      encodeOriginalPublic g N keyWidth ((code,data),keys) := by
  unfold outputBits encodeOriginalPublic
  rw [Fin.append_assoc, Fin.append_assoc]
  funext i
  simp only [Function.comp_apply, publicOutputCast]
  apply congrArg
  apply Fin.ext
  rfl

/-- Every full original public-field bit is correct, including the separate Mpk block. -/
theorem publicCircuit_eval (code : Bits s) (tape : Bits (tapeWidth g N))
    (keys : Fin (CompiledPublicData.length g N) → Bits keyWidth) :
    (publicCircuit g N keyWidth).eval (Fin.append (Fin.append code tape) (flattenBlocks keys)) =
      encodeOriginalPublic g N keyWidth
        ((code, (decodeTape g N tape).1, Generated.publish g N code (decodeTape g N tape)),keys) := by
  simp only [publicCircuit, Circuit.eval_mapOutput, Circuit.eval_fanout, Circuit.eval_relabel,
    Circuit.eval_select]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]
  change Fin.append ((sourceIOCircuit g N).eval (Fin.append code tape)) (flattenBlocks keys) ∘
    publicOutputCast g N keyWidth = _
  rw [sourceIOCircuit_eval, outputBits_with_outer]

theorem publicCircuit_law (code : Bits s)
    (keys : Fin (CompiledPublicData.length g N) → Bits keyWidth) :
    (uniform (Bits (tapeWidth g N))).map (fun tape =>
      (publicCircuit g N keyWidth).eval (Fin.append (Fin.append code tape) (flattenBlocks keys))) =
      (ConcretePublicModel.publicData g N (Generated.metadata g N) code).map
        (fun data => encodeOriginalPublic g N keyWidth ((code,data),keys)) := by
  apply eq_of_expect_eq
  intro test
  have h := congrArg (fun law => law.expect
    (fun bits => test (Fin.append bits (flattenBlocks keys) ∘ publicOutputCast g N keyWidth)))
      (sourceIOCircuit_encoded_law g N code)
  simpa only [expect_map, sourceIOCircuit_eval, outputBits_with_outer, publicCircuit_eval] using h

@[simp] theorem publicCircuit_gates : (publicCircuit g N keyWidth).gates = (sourceIOCircuit g N).gates := by
  simp [publicCircuit]

section Family
variable (s a m keyWidth : Nat → Nat) (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)

include hm hkey in
/-- Actual outer-key widths are the only added primitive-size premise. -/
theorem public_machine_polynomiallyBounded :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock (publicCircuit (g N) N (keyWidth N))) ∧
    PolynomiallyBounded (fun N =>
      (ConcreteFramedVerifierTM2.controlBits (publicCircuit (g N) N (keyWidth N))).length) := by
  have hi : PolynomiallyBounded (fun N => publicInputWidth (g N) N (keyWidth N)) :=
    polynomiallyBounded_add (input_polynomiallyBounded s a m g hm)
      (polynomiallyBounded_mul (generated_witness_polynomiallyBounded s a m g hm) hkey)
  have hs := polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  have ho := originalPublicWidth_polynomiallyBounded s a m keyWidth g hs hm hkey
  have hg : PolynomiallyBounded (fun N => (publicCircuit (g N) N (keyWidth N)).gates) := by
    simpa only [publicCircuit_gates] using gates_polynomiallyBounded s a m g hm
  exact ⟨totalClock_polynomiallyBounded _ hi hg ho, controlBits_polynomiallyBounded _ hi hg ho⟩
end Family

end NuSeal.EncodedOriginalPublicGeneration
