import Theoretical.Compiler.CompilerSignedPayloadCommon
import Theoretical.Compiler.CompilerSignedPayloadWitnessResources

set_option backward.isDefEq.respectTransparency false

/-!
# One common original extractor machine with measured polynomial resources

For each fixed evaluator graph and security index, the machine and every bit
of its finite control are selected before the public descriptor is sampled.
The same machine realizes every descriptor's original CompiledPublicData.extract.
The family remains nonuniform in the evaluator graph/security index. Uniform
machine generation and complete cryptographic/QPT composition are separate.
-/
noncomputable section
namespace NuSeal.CompilerSignedPayload
open Compiler NandArithmetic Turing Computability

theorem commonExtractionCircuit_input_resources {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    let c := commonExtractionCircuit g N
    let L := compiledInputLength g N
    c.gates ≤ 500 * (L + 1) ^ 5 ∧
      NandTM2Framing.literalSize c ≤ 504000 * (L + 1) ^ 10 ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ 120000000000000 * (L + 1) ^ 20 ∧
      NandTM2Framing.totalClock c ≤ 7000000000000 * (L + 1) ^ 20 :=
  compiledExtractionCircuit_input_resources g (fun _ => false) N

/-- The machine argument does not depend on code. Every original guarded input
has a real ordinary-input run with the same numerical polynomial. -/
def commonExtractionOutputsInInputTime {s a m : Nat} (g : EvaluatorGraph s a m)
    (N : Nat) (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (ω : CompiledPublicData.Witness g N) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (commonExtractionCircuit g N))
      (List.ofFn (Fin.append tape ω))
      (some (List.ofFn (CompiledPublicData.extract g N code tape ω)))
      (7000000000000 * (compiledInputLength g N + 1) ^ 20) where
  steps := NandTM2Framing.totalClock (commonExtractionCircuit g N)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, commonExtractionCircuit_eval g N code] using
      (NandTM2Framing.outputsInExactTime (commonExtractionCircuit g N) (Fin.append tape ω)).evals_in_steps
  steps_le_m := (commonExtractionCircuit_input_resources g N).2.2.2

theorem commonExtractionCircuit_eval_bits {s a m : Nat} (g : EvaluatorGraph s a m)
    (N : Nat) (code : Fin s → Bool) (x : Fin (compiledInputLength g N) → Bool) :
    (commonExtractionCircuit g N).eval x = compiledExtractionBits g code N x := by
  simpa only [Fin.append_castAdd_natAdd, compiledExtractionBits] using commonExtractionCircuit_eval g N code
    (fun i => x (i.castAdd (CompiledPublicData.length g N)))
    (fun j => x (j.natAdd (CompiledPublicData.tapeLength g N)))

/-- Even though the specification is indexed by code, the actual TM2 field is
literally the same common machine, not merely one equivalent choice per code. -/
def commonExtractionComputableInInputPolyTime {s a m : Nat} (g : EvaluatorGraph s a m)
    (N : Nat) (code : Fin s → Bool) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (compiledInputLength g N)).encode
      (NandTM2.vectorEncoding a).encode (compiledExtractionBits g code N) where
  tm := NandTM2Framing.circuitMachine (commonExtractionCircuit g N)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 7000000000000 * (Polynomial.X + 1) ^ 20
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine (commonExtractionCircuit g N))
      (List.map id (List.ofFn x)) (some (List.map id (List.ofFn (compiledExtractionBits g code N x)))) _
    simpa only [NandTM2.vectorEncoding, List.map_id, Fin.append_castAdd_natAdd,
      compiledExtractionBits, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, List.length_ofFn] using
      commonExtractionOutputsInInputTime g N code
        (fun i => x (i.castAdd (CompiledPublicData.length g N)))
        (fun j => x (j.natAdd (CompiledPublicData.tapeLength g N)))

/-- A polynomial graph-wire bound yields one polynomially bounded common
machine per index, simultaneously valid for every random public descriptor.
No descriptor-dependent advice, clock hypothesis or leaf realization is supplied. -/
theorem generated_commonExtraction_family_implementation {descriptions secrets wires : Nat → Nat}
    (g : ∀ N, EvaluatorGraph (descriptions N) (secrets N) (wires N))
    (hgraph : WrapperResources.PolynomiallyBounded wires) :
    ∃ clock control : WrapperResources.Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (commonExtractionCircuit (g N) N)).length ≤ control.eval N ∧
      ∀ (code : Fin (descriptions N) → Bool)
        (tape : CompiledPublicData.Tape (g N) N) (ω : CompiledPublicData.Witness (g N) N),
        Nonempty (TM2OutputsInTime
          (NandTM2Framing.circuitMachine (commonExtractionCircuit (g N) N))
          (List.ofFn (Fin.append tape ω))
          (some (List.ofFn (CompiledPublicData.extract (g N) N code tape ω))) (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ :=
    generated_compiledExtraction_family_implementation g (fun _ _ => false) hgraph
  refine ⟨clock, control, fun N => ⟨(h N).1, fun code tape ω => ?_⟩⟩
  have he := compiled_extract_code_independent (g N) N (fun _ => false) code tape ω
  simpa only [he, commonExtractionCircuit] using (h N).2 tape ω

end NuSeal.CompilerSignedPayload
