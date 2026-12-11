import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationLaw
import Theoretical.Transfer.ConstructedPublicTestResources

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Actual gates, literal/control bits and TM2 cost of original public generation

Every runtime source, compiler tape and M tape bit is charged. Polynomial
families are nonuniform; this file does not assume or claim uniform construction
of generated primes, combinatorial constants or the complete circuit graph.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPublicGeneration
open InnerMatrixScheme EncodedOriginalPayload CompilerCompCircuit CompilerCompAssembly
open FiniteRealLaw NandArithmetic WrapperResources NandMachineFamilyResources

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

/-- Exactly one common compiler graph and exactly one original M keygen graph. -/
theorem sourceIOCircuit_gates :
    (sourceIOCircuit g N).gates = 3+(commonCompiledCircuit g N).gates+
      (InnerMatrixKeyGenCircuit.circuit (Generated.config g N) (config_n_pos g N)).gates := by
  simp [sourceIOCircuit, circuit, frameCircuit, publicKeyCircuit, statementSourceCircuit]

def gateBound : Nat := 3+commonCompiledGateBound g N+
  InnerMatrixKeyGenCircuit.gateBound (Generated.config g N)

theorem sourceIOCircuit_gates_le : (sourceIOCircuit g N).gates ≤ gateBound g N := by
  rw [sourceIOCircuit_gates]
  exact Nat.add_le_add (Nat.add_le_add_left (commonCompiledCircuit_gates_le g N) 3)
    (InnerMatrixKeyGenCircuit.circuit_gates_le (Generated.config g N) (config_n_pos g N))

def literalBound : Nat :=
  let n := sourceIOInputWidth g N
  let h := gateBound g N
  n+h*(2*(n+h)+3)+outputLength g N*(n+h+2)+3

def timeBound : Nat := 24*(sourceIOInputWidth g N+literalBound g N)^2
def fullControlBound : Nat := 434*(literalBound g N+30)^2

theorem sourceIOCircuit_literal_le : NandTM2Framing.literalSize (sourceIOCircuit g N) ≤
    literalBound g N :=
  CompilerTagCircuit.literalSize_le_of_gates_le _ _ (sourceIOCircuit_gates_le g N)

theorem sourceIOCircuit_clock_le : NandTM2Framing.totalClock (sourceIOCircuit g N) ≤ timeBound g N := by
  have h := NandTM2Framing.totalClock_le (sourceIOCircuit g N) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (sourceIOCircuit_literal_le g N) _) 2))

theorem sourceIOCircuit_fullControl_le :
    (ConcreteFramedVerifierTM2.controlBits (sourceIOCircuit g N)).length ≤ fullControlBound g N :=
  (ConcreteFramedVerifierTM2.controlBits_bound _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (sourceIOCircuit_literal_le g N) 30) 2))

/-- Real Boolean TM2 execution, for every source and complete original tape. -/
def outputsInTime (code : Bits s) (tape : Bits (tapeWidth g N)) :
    Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (sourceIOCircuit g N))
      (List.ofFn (Fin.append code tape))
      (some (List.ofFn (outputBits g N code
        ((decodeTape g N tape).1, Generated.publish g N code (decodeTape g N tape)))))
      (timeBound g N) where
  steps := NandTM2Framing.totalClock (sourceIOCircuit g N)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, sourceIOCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (sourceIOCircuit g N) (Fin.append code tape)).evals_in_steps
  steps_le_m := sourceIOCircuit_clock_le g N

section Family
variable (s a m : Nat → Nat) (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m)

include hm in
theorem keygen_sizes_polynomiallyBounded :
    PolynomiallyBounded (fun N => InnerMatrixKeyGenCircuit.inputLength (Generated.config (g N) N)) ∧
    PolynomiallyBounded (fun N => InnerMatrixKeyGenCircuit.outputLength (Generated.config (g N) N)) ∧
    PolynomiallyBounded (fun N => InnerMatrixKeyGenCircuit.gateBound (Generated.config (g N) N)) := by
  have hn := generated_n_polynomiallyBounded s a m g hm
  exact InnerMatrixKeyGenCircuit.size_gate_bounds _ hn
    (polynomiallyBounded_of_le hn (fun N => parameter_b_le_n (CompiledPublicData.parameters (g N) N)))
    (parameter_coefficients_polynomiallyBounded _ hn)

include hm in
theorem tape_polynomiallyBounded : PolynomiallyBounded (fun N => tapeWidth (g N) N) := by
  have hk : PolynomiallyBounded (fun N => keyTapeWidth (Generated.config (g N) N)) :=
    polynomiallyBounded_of_le (keygen_sizes_polynomiallyBounded s a m g hm).1 (fun N => by
      rw [keyTapeWidth_eq, InnerMatrixKeyGenCircuit.inputLength_eq]
      omega)
  exact polynomiallyBounded_add (generated_publicTape_polynomiallyBounded s a m g hm) hk

include hm in
theorem input_polynomiallyBounded : PolynomiallyBounded (fun N => sourceIOInputWidth (g N) N) :=
  polynomiallyBounded_add
    (polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1))
    (tape_polynomiallyBounded s a m g hm)

include hm in
theorem output_polynomiallyBounded : PolynomiallyBounded (fun N => outputLength (g N) N) := by
  have hp : PolynomiallyBounded (fun N => publicWidth (Generated.config (g N) N)) :=
    polynomiallyBounded_of_le (keygen_sizes_polynomiallyBounded s a m g hm).2.1 (fun N => by
      rw [publicWidth_eq, InnerMatrixKeyGenCircuit.outputLength_eq]
      omega)
  exact polynomiallyBounded_add (ConstructedPublicTestCircuit.compInput_polynomiallyBounded s a m g hm) hp

include hm in
theorem gates_polynomiallyBounded : PolynomiallyBounded (fun N => (sourceIOCircuit (g N) N).gates) := by
  have hcomp := ConstructedPublicTestCircuit.statement_gates_polynomiallyBounded s a m (fun _ => 0) g hm
  have hkey : PolynomiallyBounded (fun N =>
      (InnerMatrixKeyGenCircuit.circuit (Generated.config (g N) N) (config_n_pos (g N) N)).gates) :=
    polynomiallyBounded_of_le (keygen_sizes_polynomiallyBounded s a m g hm).2.2
      (fun N => InnerMatrixKeyGenCircuit.circuit_gates_le _ _)
  simp only [sourceIOCircuit_gates]
  simpa only [statementCircuit_gates] using polynomiallyBounded_add hcomp hkey

include hm in
theorem machine_polynomiallyBounded :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock (sourceIOCircuit (g N) N)) ∧
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits (sourceIOCircuit (g N) N)).length) := by
  have hi := input_polynomiallyBounded s a m g hm
  have ho := output_polynomiallyBounded s a m g hm
  have hg := gates_polynomiallyBounded s a m g hm
  exact ⟨totalClock_polynomiallyBounded _ hi hg ho, controlBits_polynomiallyBounded _ hi hg ho⟩

include hm in
/-- SourceIO and publicData regeneration are implemented without an efficiency premise. -/
theorem family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (sourceIOCircuit (g N) N)).length ≤ control.eval N ∧
      ∀ (code : Bits (s N)) (tape : Bits (tapeWidth (g N) N)),
        Nonempty (Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (sourceIOCircuit (g N) N))
          (List.ofFn (Fin.append code tape))
          (some (List.ofFn (outputBits (g N) N code
            ((decodeTape (g N) N tape).1, Generated.publish (g N) N code (decodeTape (g N) N tape)))))
          (clock.eval N)) := by
  obtain ⟨clock,ht⟩ := (machine_polynomiallyBounded s a m g hm).1
  obtain ⟨control,hc⟩ := (machine_polynomiallyBounded s a m g hm).2
  refine ⟨clock,control,fun N => ⟨hc N,fun code tape => ?_⟩⟩
  exact ⟨{
    steps := NandTM2Framing.totalClock (sourceIOCircuit (g N) N)
    evals_in_steps := by
      simpa only [NandTM2Framing.outputsInExactTime, sourceIOCircuit_eval] using
        (NandTM2Framing.outputsInExactTime
          (sourceIOCircuit (g N) N) (Fin.append code tape)).evals_in_steps
    steps_le_m := ht N
  }⟩
end Family

end NuSeal.EncodedOriginalPublicGeneration
