import Theoretical.Encryption.Encoded.EncodedOriginalPublicPreprocessing
import Theoretical.Transfer.ConstructedPublicTestResources

/-!
# Actual TM2 implementation of original public preprocessing

The bounds charge every input bit, output bit, unary wire address, transition
table entry, and start-label bit. Polynomial families follow from original
graph and primitive input widths; preprocessing efficiency is not a premise.
The finite machine family is nonuniform, as are the existing NAND families.
-/
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedOriginalPublicPreprocessing
open NandArithmetic EncodedOriginalPayload CompilerCompAssembly WrapperResources
open NandMachineFamilyResources

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
  (N payloadLength keyWidth dWidth : Nat)

def literalBound : Nat :=
  let n := contextWidth g N keyWidth dWidth
  let h := gateBound g N
  n+h*(2*(n+h)+3)+outputWidth g N payloadLength keyWidth dWidth*(n+h+2)+3

def timeBound : Nat :=
  24*(contextWidth g N keyWidth dWidth+literalBound g N payloadLength keyWidth dWidth)^2

def fullControlBound : Nat := 434*(literalBound g N payloadLength keyWidth dWidth+30)^2

theorem circuit_literal_le : NandTM2Framing.literalSize (circuit g N payloadLength keyWidth dWidth) ≤
    literalBound g N payloadLength keyWidth dWidth :=
  CompilerTagCircuit.literalSize_le_of_gates_le _ _ (circuit_gates_le g N payloadLength keyWidth dWidth)

theorem circuit_clock_le : NandTM2Framing.totalClock (circuit g N payloadLength keyWidth dWidth) ≤
    timeBound g N payloadLength keyWidth dWidth := by
  have h := NandTM2Framing.totalClock_le (circuit g N payloadLength keyWidth dWidth) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (circuit_literal_le g N payloadLength keyWidth dWidth)
      (contextWidth g N keyWidth dWidth)) 2))

theorem circuit_fullControl_le :
    (ConcreteFramedVerifierTM2.controlBits (circuit g N payloadLength keyWidth dWidth)).length ≤
      fullControlBound g N payloadLength keyWidth dWidth :=
  (ConcreteFramedVerifierTM2.controlBits_bound _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right
      (circuit_literal_le g N payloadLength keyWidth dWidth) 30) 2))

/-- The real machine consumes original P,d and emits the complete extras block. -/
def outputsInTime (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (circuit g N payloadLength keyWidth dWidth))
      (List.ofFn (encodePublicDescription g N keyWidth p d))
      (some (List.ofFn (encodeExtras g N payloadLength keyWidth dWidth p d)))
      (timeBound g N payloadLength keyWidth dWidth) where
  steps := NandTM2Framing.totalClock (circuit g N payloadLength keyWidth dWidth)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, circuit_eval] using
      (NandTM2Framing.outputsInExactTime (circuit g N payloadLength keyWidth dWidth)
        (encodePublicDescription g N keyWidth p d)).evals_in_steps
  steps_le_m := circuit_clock_le g N payloadLength keyWidth dWidth

section Family
variable (s a m payload keyWidth dWidth : Nat → Nat)
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)
  (hkey : PolynomiallyBounded keyWidth) (hd : PolynomiallyBounded dWidth)

include hm hkey hd in
theorem context_polynomiallyBounded :
    PolynomiallyBounded (fun N => contextWidth (g N) N (keyWidth N) (dWidth N)) := by
  have hs := polynomiallyBounded_of_le hm
    (fun N => (evaluator_input_gate_bounds (g N)).1)
  exact polynomiallyBounded_add (originalPublicWidth_polynomiallyBounded s a m keyWidth g hs hm hkey) hd

include hm hp hkey hd in
theorem output_polynomiallyBounded :
    PolynomiallyBounded (fun N => outputWidth (g N) N (payload N) (keyWidth N) (dWidth N)) := by
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hK := generated_kappa_polynomiallyBounded s a m payload g hm hp
  have hknown : PolynomiallyBounded (fun N => known (g N) N (payload N)) :=
    polynomiallyBounded_add hK (polynomiallyBounded_add hL (polynomiallyBounded_const 1))
  exact polynomiallyBounded_add (polynomiallyBounded_mul hL hkey)
    (polynomiallyBounded_add hknown (polynomiallyBounded_add hknown
      (context_polynomiallyBounded s a m keyWidth dWidth g hm hkey hd)))

include hm in
theorem gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (circuit (g N) N (payload N) (keyWidth N) (dWidth N)).gates) := by
  have h := polynomiallyBounded_add (polynomiallyBounded_const 3)
    (ConstructedPublicTestCircuit.statement_gates_polynomiallyBounded s a m payload g hm)
  simpa only [circuit_gates, statementCircuit_gates, ← Nat.add_assoc, Nat.reduceAdd] using h

include hm hp hkey hd in
/-- Complete actual execution and full finite control are derived, not assumed. -/
theorem machine_polynomiallyBounded :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock
      (circuit (g N) N (payload N) (keyWidth N) (dWidth N))) ∧
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits
      (circuit (g N) N (payload N) (keyWidth N) (dWidth N))).length) := by
  have hi := context_polynomiallyBounded s a m keyWidth dWidth g hm hkey hd
  have ho := output_polynomiallyBounded s a m payload keyWidth dWidth g hm hp hkey hd
  have hg := gates_polynomiallyBounded s a m payload keyWidth dWidth g hm
  exact ⟨totalClock_polynomiallyBounded _ hi hg ho, controlBits_polynomiallyBounded _ hi hg ho⟩

include hm hp hkey hd in
/-- A single fixed machine per size works on every public sample and descriptor.
Only numerical sizes of the graph, payload and actual primitive input bits are
hypotheses; there is no host-map efficiency or cached-statement premise. -/
theorem family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (circuit (g N) N (payload N) (keyWidth N) (dWidth N))).length ≤ control.eval N ∧
      ∀ (p : OriginalPublic (g N) N (keyWidth N)) (d : Bits (dWidth N)),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (circuit (g N) N (payload N) (keyWidth N) (dWidth N)))
          (List.ofFn (encodePublicDescription (g N) N (keyWidth N) p d))
          (some (List.ofFn (encodeExtras (g N) N (payload N) (keyWidth N) (dWidth N) p d)))
          (clock.eval N)) := by
  obtain ⟨clock, ht⟩ := (machine_polynomiallyBounded s a m payload keyWidth dWidth g hm hp hkey hd).1
  obtain ⟨control, hc⟩ := (machine_polynomiallyBounded s a m payload keyWidth dWidth g hm hp hkey hd).2
  refine ⟨clock, control, fun N => ⟨hc N, fun p d => ?_⟩⟩
  exact ⟨{
    steps := NandTM2Framing.totalClock (circuit (g N) N (payload N) (keyWidth N) (dWidth N))
    evals_in_steps := by
      simpa only [NandTM2Framing.outputsInExactTime, circuit_eval] using
        (NandTM2Framing.outputsInExactTime (circuit (g N) N (payload N) (keyWidth N) (dWidth N))
          (encodePublicDescription (g N) N (keyWidth N) p d)).evals_in_steps
    steps_le_m := ht N
  }⟩
end Family

end NuSeal.EncodedOriginalPublicPreprocessing
