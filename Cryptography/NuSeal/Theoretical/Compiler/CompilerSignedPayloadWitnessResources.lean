import Theoretical.Compiler.CompilerSignedPayloadResources
import Theoretical.Compiler.CompilerSignedPayloadWitness
import Theoretical.Encryption.WrapperResourcesSizes

set_option backward.isDefEq.respectTransparency false

/-!
# Machine certificates on the original guarded extraction format

The original full guarded KE witness, public tape, descriptor-independent
compiled layout, and secret-only extraction output are retained exactly. The
unused guard is still present on the ordinary input tape and is charged. Every
resource polynomial is common to all fixed public parameters and graphs.

These are actual nonuniform Boolean TM2 executions, not uniform compiler or
whole cryptographic wrapper certificates.
-/
set_option maxHeartbeats 2000000

noncomputable section
namespace NuSeal.CompilerSignedPayload
open Compiler NandArithmetic SourceEncoding Turing Computability

/-- The original KE codec adds exactly one guard to the charged payload. -/
theorem guardedInputLength_eq {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    guardedInputLength p N = inputLength p N + 1 := by
  unfold guardedInputLength inputLength KEWitnessEncoding.witnessLength
  rw [← payloadLength_eq_original p N]
  omega

/-- The original compiled layout changes types but not the physical bit count. -/
theorem compiledInputLength_eq {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    compiledInputLength g N = guardedInputLength (g.pinned code) N := by
  unfold compiledInputLength guardedInputLength
  rw [CompiledPublicData.tapeLength_eq g N code]
  exact congrArg (Nat.add (CompiledPublicData.tapeLength g N))
    (CompiledPublicData.length_eq g N code).symm

/-- The guard changes neither gates nor the original raw-output semantics. -/
theorem guardedRawExtCircuit_gates_le_input {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (guardedRawExtCircuit p N).gates ≤ 500 * (guardedInputLength p N + 1) ^ 5 := by
  rw [guardedRawExtCircuit, Circuit.gates_relabel]
  exact (rawExtCircuit_gates_le_input p N).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by rw [guardedInputLength_eq]; omega) 5))

/-- Selecting the evaluator's secret outputs and relabeling adds no gates. -/
theorem compiledExtractionCircuit_gates_eq {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    (compiledExtractionCircuit g code N).gates = (rawExtCircuit (g.pinned code) N).gates := by
  simp [compiledExtractionCircuit, generatedScalarExtCircuit, guardedRawExtCircuit]

theorem compiledExtractionCircuit_gates_le_input {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    (compiledExtractionCircuit g code N).gates ≤ 500 * (compiledInputLength g N + 1) ^ 5 := by
  rw [compiledExtractionCircuit_gates_eq, compiledInputLength_eq g code N]
  simpa only [guardedRawExtCircuit, Circuit.gates_relabel] using
    guardedRawExtCircuit_gates_le_input (g.pinned code) N

/-- Output bits are charged to the ordinary input even after secret projection. -/
theorem secretBits_le_compiledInputLength {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) : a ≤ compiledInputLength g N := by
  rw [compiledInputLength_eq g code N, guardedInputLength_eq]
  have h := inputs_le_inputLength (g.pinned code) N
  omega

/-- Shared serialization and machine consequences for the two relabeled graphs. -/
theorem circuit_input_resources_of_gate_bound {L n : Nat} (c : Circuit L n)
    (hn : n ≤ L) (hg : c.gates ≤ 500 * (L + 1) ^ 5) :
    NandTM2Framing.literalSize c ≤ 504000 * (L + 1) ^ 10 ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ 120000000000000 * (L + 1) ^ 20 ∧
      NandTM2Framing.totalClock c ≤ 7000000000000 * (L + 1) ^ 20 := by
  have hl : NandTM2Framing.literalSize c ≤ 504000 * (L + 1) ^ 10 :=
    (NandTM2Framing.literalSize_le c).trans (rawExtLiteral_le_inputPolynomial L n _ hn hg)
  have h1 : 1 ≤ (L + 1) ^ 10 := by
    have h : 0 < (L + 1) ^ 10 := by positivity
    omega
  have hL : L ≤ (L + 1) ^ 10 := (by omega : L ≤ L + 1).trans
    (le_self_pow (by omega : 1 ≤ L + 1) (by decide : 10 ≠ 0))
  refine ⟨hl, ?_, ?_⟩
  · have hb : NandTM2Framing.literalSize c + 30 ≤ 504030 * (L + 1) ^ 10 := by omega
    calc
      _ ≤ 434 * (NandTM2Framing.literalSize c + 30) ^ 2 :=
        ConcreteFramedVerifierTM2.controlBits_bound c
      _ ≤ 434 * (504030 * (L + 1) ^ 10) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = 110256068550600 * (L + 1) ^ 20 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · have hb : L + NandTM2Framing.literalSize c ≤ 504001 * (L + 1) ^ 10 := by omega
    have ht := NandTM2Framing.totalClock_le c (fun _ => false)
    simp only [List.length_ofFn] at ht
    calc
      _ ≤ 24 * (L + NandTM2Framing.literalSize c) ^ 2 := ht
      _ ≤ 24 * (504001 * (L + 1) ^ 10) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = 6096408192024 * (L + 1) ^ 20 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- Guarded literal original extraction, including the full control table. -/
theorem guardedRawExtCircuit_input_resources {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    let c := guardedRawExtCircuit p N
    let L := guardedInputLength p N
    c.gates ≤ 500 * (L + 1) ^ 5 ∧
      NandTM2Framing.literalSize c ≤ 504000 * (L + 1) ^ 10 ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ 120000000000000 * (L + 1) ^ 20 ∧
      NandTM2Framing.totalClock c ≤ 7000000000000 * (L + 1) ^ 20 := by
  have hg := guardedRawExtCircuit_gates_le_input p N
  refine ⟨hg, circuit_input_resources_of_gate_bound _ ?_ hg⟩
  rw [guardedInputLength_eq]
  exact (inputs_le_inputLength p N).trans (Nat.le_add_right _ _)

/-- Literal `CompiledPublicData.extract` has all four common resource bounds. -/
theorem compiledExtractionCircuit_input_resources {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    let c := compiledExtractionCircuit g code N
    let L := compiledInputLength g N
    c.gates ≤ 500 * (L + 1) ^ 5 ∧
      NandTM2Framing.literalSize c ≤ 504000 * (L + 1) ^ 10 ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ 120000000000000 * (L + 1) ^ 20 ∧
      NandTM2Framing.totalClock c ≤ 7000000000000 * (L + 1) ^ 20 := by
  have hg := compiledExtractionCircuit_gates_le_input g code N
  exact ⟨hg, circuit_input_resources_of_gate_bound _ (secretBits_le_compiledInputLength g code N) hg⟩

/-- Direct ordinary-input run with the original public tape and full witness. -/
def guardedRawExtOutputsInInputTime {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (tape : Fin (p.rawTapeLength N) → Bool)
    (ω : KEWitnessEncoding.Witness (p.compilerParameters N).coefficientCount
      (p.compilerParameters N).radius) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (guardedRawExtCircuit p N))
      (List.ofFn (guardedInput p N tape ω))
      (some (List.ofFn (p.RawScalarExt N (List.ofFn tape)
        (KEWitnessEncoding.unflattenAnswer p N (KEWitnessEncoding.decode (p.compilerParameters N).radius ω)))))
      (7000000000000 * (guardedInputLength p N + 1) ^ 20) where
  steps := NandTM2Framing.totalClock (guardedRawExtCircuit p N)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, guardedRawExtCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (guardedRawExtCircuit p N) (guardedInput p N tape ω)).evals_in_steps
  steps_le_m := (guardedRawExtCircuit_input_resources p N).2.2.2

/-- Direct machine run returns the exact public extraction interface used by
the original reduction, without a guard-validity or witness-validity premise. -/
def compiledExtractionOutputsInInputTime {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (tape : CompiledPublicData.Tape g N)
    (ω : CompiledPublicData.Witness g N) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (compiledExtractionCircuit g code N))
      (List.ofFn (Fin.append tape ω))
      (some (List.ofFn (CompiledPublicData.extract g N code tape ω)))
      (7000000000000 * (compiledInputLength g N + 1) ^ 20) where
  steps := NandTM2Framing.totalClock (compiledExtractionCircuit g code N)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, compiledExtractionCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (compiledExtractionCircuit g code N) (Fin.append tape ω)).evals_in_steps
  steps_le_m := (compiledExtractionCircuit_input_resources g code N).2.2.2

/-- The original compiled extraction function on a single ordinary bit vector. -/
def compiledExtractionBits {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (x : Fin (compiledInputLength g N) → Bool) : Fin a → Bool :=
  CompiledPublicData.extract g N code
    (fun i => x (i.castAdd (CompiledPublicData.length g N)))
    (fun j => x (j.natAdd (CompiledPublicData.tapeLength g N)))

theorem compiledExtractionCircuit_eval_bits {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (x : Fin (compiledInputLength g N) → Bool) :
    (compiledExtractionCircuit g code N).eval x = compiledExtractionBits g code N x := by
  simpa only [Fin.append_castAdd_natAdd, compiledExtractionBits] using compiledExtractionCircuit_eval g code N
    (fun i => x (i.castAdd (CompiledPublicData.length g N)))
    (fun j => x (j.natAdd (CompiledPublicData.tapeLength g N)))

/-- Standard mathlib polytime for the actual compiled extraction interface. -/
def compiledExtractionComputableInInputPolyTime {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (compiledInputLength g N)).encode
      (NandTM2.vectorEncoding a).encode (compiledExtractionBits g code N) where
  tm := NandTM2Framing.circuitMachine (compiledExtractionCircuit g code N)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 7000000000000 * (Polynomial.X + 1) ^ 20
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine (compiledExtractionCircuit g code N))
      (List.map id (List.ofFn x)) (some (List.map id (List.ofFn (compiledExtractionBits g code N x)))) _
    simpa only [NandTM2.vectorEncoding, List.map_id, Fin.append_castAdd_natAdd,
      compiledExtractionBits, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, List.length_ofFn] using
      compiledExtractionOutputsInInputTime g code N
        (fun i => x (i.castAdd (CompiledPublicData.length g N)))
        (fun j => x (j.natAdd (CompiledPublicData.tapeLength g N)))

/-- Polynomial compiled-input sizes imply actual nonuniform extraction runs
and full control bounds. The machine semantics remain the literal old interface. -/
theorem compiledExtraction_family_implementation {descriptions secrets wires : Nat → Nat}
    (g : ∀ N, EvaluatorGraph (descriptions N) (secrets N) (wires N))
    (code : ∀ N, Fin (descriptions N) → Bool)
    (hL : WrapperResources.PolynomiallyBounded (fun N => compiledInputLength (g N) N)) :
    ∃ clock control : WrapperResources.Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (compiledExtractionCircuit (g N) (code N) N)).length ≤
        control.eval N ∧
      ∀ (tape : CompiledPublicData.Tape (g N) N) (ω : CompiledPublicData.Witness (g N) N),
        Nonempty (TM2OutputsInTime
          (NandTM2Framing.circuitMachine (compiledExtractionCircuit (g N) (code N) N))
          (List.ofFn (Fin.append tape ω))
          (some (List.ofFn (CompiledPublicData.extract (g N) N (code N) tape ω))) (clock.eval N)) := by
  have hg : WrapperResources.PolynomiallyBounded
      (fun N => (compiledExtractionCircuit (g N) (code N) N).gates) := by
    apply WrapperResources.polynomiallyBounded_of_le
      (WrapperResources.polynomiallyBounded_mul (WrapperResources.polynomiallyBounded_const 500)
        (NandMachineFamilyResources.polynomiallyBounded_pow
          (WrapperResources.polynomiallyBounded_add hL
            (WrapperResources.polynomiallyBounded_const 1)) 5))
    exact fun N => compiledExtractionCircuit_gates_le_input (g N) (code N) N
  have ho : WrapperResources.PolynomiallyBounded secrets :=
    WrapperResources.polynomiallyBounded_of_le hL
      (fun N => secretBits_le_compiledInputLength (g N) (code N) N)
  obtain ⟨clock, control, h⟩ := NandMachineFamilyResources.exists_polynomial_family_implementation
    (fun N => compiledExtractionCircuit (g N) (code N) N) hL hg ho
  refine ⟨clock, control, fun N => ⟨(h N).1, fun tape ω => ?_⟩⟩
  simpa only [compiledExtractionCircuit_eval] using (h N).2 (Fin.append tape ω)

/-- Original generated tape and guarded witness sizes follow from graph wires;
there is no extra capacity, public-width, or witness-size assumption. -/
theorem compiledInputLength_polynomiallyBounded {descriptions secrets wires : Nat → Nat}
    (g : ∀ N, EvaluatorGraph (descriptions N) (secrets N) (wires N))
    (hgraph : WrapperResources.PolynomiallyBounded wires) :
    WrapperResources.PolynomiallyBounded (fun N => compiledInputLength (g N) N) :=
  WrapperResources.polynomiallyBounded_add
    (WrapperResources.generated_publicTape_polynomiallyBounded _ _ _ g hgraph)
    (WrapperResources.generated_witness_polynomiallyBounded _ _ _ g hgraph)

/-- A polynomial graph-wire envelope alone yields real extraction runs and
full finite controls for the generated original public-data interface. Descriptor
values remain fixed compiled parameters; this does not claim uniform generation. -/
theorem generated_compiledExtraction_family_implementation {descriptions secrets wires : Nat → Nat}
    (g : ∀ N, EvaluatorGraph (descriptions N) (secrets N) (wires N))
    (code : ∀ N, Fin (descriptions N) → Bool)
    (hgraph : WrapperResources.PolynomiallyBounded wires) :
    ∃ clock control : WrapperResources.Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (compiledExtractionCircuit (g N) (code N) N)).length ≤
        control.eval N ∧
      ∀ (tape : CompiledPublicData.Tape (g N) N) (ω : CompiledPublicData.Witness (g N) N),
        Nonempty (TM2OutputsInTime
          (NandTM2Framing.circuitMachine (compiledExtractionCircuit (g N) (code N) N))
          (List.ofFn (Fin.append tape ω))
          (some (List.ofFn (CompiledPublicData.extract (g N) N (code N) tape ω))) (clock.eval N)) :=
  compiledExtraction_family_implementation g code (compiledInputLength_polynomiallyBounded g hgraph)

end NuSeal.CompilerSignedPayload
