import Theoretical.Source.EncodedSourceIOPinsSerialization
import Theoretical.Circuits.NandMachineFamilyResources

set_option backward.isDefEq.respectTransparency false

/-!
# Measured resources of the internally pinned source-code preprocessor

The polynomial envelopes charge the real generator's NAND gates, raw input and
output tapes, serialized program literals, execution clock, and complete finite
control. Families are nonuniform in the public index. No backend runtime or
opaque serializer certificate is assumed.
-/
namespace NuSeal.EncodedSourceIOPins
open NandArithmetic UniversalNand WrapperResources NandMachineFamilyResources

set_option maxRecDepth 1024
set_option maxHeartbeats 2000000

attribute [local irreducible] generator generatorGateBound

/-- The actual framing bound with the proved generator gate envelope substituted. -/
def generatorLiteralBound (n t : Nat) : Nat :=
  descriptionBits (n+2) t + generatorGateBound n t *
    (2*(descriptionBits (n+2) t+generatorGateBound n t)+3) +
    descriptionBits n (3+t)*(descriptionBits (n+2) t+generatorGateBound n t+2)+3

def generatorClockBound (n t : Nat) : Nat :=
  24*(descriptionBits (n+2) t+generatorLiteralBound n t)^2

def generatorControlBound (n t : Nat) : Nat :=
  434*(generatorLiteralBound n t+30)^2

attribute [local irreducible] generatorLiteralBound generatorClockBound generatorControlBound

theorem generator_literal_le {n : Nat} (seed : Fin n) (t : Nat) :
    NandTM2Framing.literalSize (generator seed t) ≤ generatorLiteralBound n t := by
  apply (NandTM2Framing.literalSize_le _).trans
  have hg := generator_gates_le seed t
  unfold generatorLiteralBound
  gcongr

theorem generator_clock_le {n : Nat} (seed : Fin n) (t : Nat) :
    NandTM2Framing.totalClock (generator seed t) ≤ generatorClockBound n t := by
  have h := NandTM2Framing.totalClock_le (generator seed t) (fun _ => false)
  simp only [List.length_ofFn] at h
  apply h.trans
  unfold generatorClockBound
  gcongr
  exact generator_literal_le seed t

theorem generator_control_le {n : Nat} (seed : Fin n) (t : Nat) :
    (ConcreteFramedVerifierTM2.controlBits (generator seed t)).length ≤
      generatorControlBound n t := by
  apply (ConcreteFramedVerifierTM2.controlBits_bound _).trans
  unfold generatorControlBound
  gcongr
  exact generator_literal_le seed t

/-- Exact typed-code output on the raw tape with a fully numerical time bound. -/
theorem generator_machine {n t : Nat} (seed : Fin n) (c : Code (n+2) t) :
    Nonempty (Turing.TM2OutputsInTime
      (NandTM2Framing.circuitMachine (generator seed t)) (List.ofFn c.serialize.bits)
      (some (List.ofFn (closedCode seed c).serialize.bits)) (generatorClockBound n t)) := by
  have hrun := (NandTM2Framing.outputsInExactTime (generator seed t) c.serialize.bits).evals_in_steps
  simp only [NandTM2Framing.outputsInExactTime, generator_eval] at hrun
  exact ⟨{
    steps := NandTM2Framing.totalClock (generator seed t)
    evals_in_steps := hrun
    steps_le_m := generator_clock_le seed t
  }⟩

section Family
variable (n t : Nat → Nat) (seed : ∀ N, Fin (n N))
  (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t)

include hn ht in
theorem generator_input_polynomiallyBounded :
    PolynomiallyBounded (fun N => descriptionBits (n N+2) (t N)) := by
  simp_rw [descriptionBits_polynomial]
  repeat first
    | assumption
    | exact polynomiallyBounded_const _
    | apply polynomiallyBounded_add
    | apply polynomiallyBounded_mul

include hn ht in
theorem generator_output_polynomiallyBounded :
    PolynomiallyBounded (fun N => descriptionBits (n N) (3+t N)) := by
  simp_rw [descriptionBits_polynomial]
  repeat first
    | assumption
    | exact polynomiallyBounded_const _
    | apply polynomiallyBounded_add
    | apply polynomiallyBounded_mul

include hn ht in
theorem generatorGateBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => generatorGateBound (n N) (t N)) := by
  unfold generatorGateBound
  have ht2 := polynomiallyBounded_pow ht 2
  have hrow := polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) ht) (polynomiallyBounded_const 7)
  have hw := polynomiallyBounded_add (polynomiallyBounded_add hn ht) (polynomiallyBounded_const 3)
  have ha := polynomiallyBounded_add (polynomiallyBounded_add ht (polynomiallyBounded_const 4))
    (polynomiallyBounded_mul hrow hw)
  have hb := polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_const 20) ht2)
          (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 20) hn) ht))
        (polynomiallyBounded_mul (polynomiallyBounded_const 100) ht))
      (polynomiallyBounded_mul (polynomiallyBounded_const 20) hn))
    (polynomiallyBounded_const 123)
  exact polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_const 6) (polynomiallyBounded_mul ha hb))
    (polynomiallyBounded_mul (polynomiallyBounded_mul hrow hw)
      (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 5) ht)
        (polynomiallyBounded_const 25)))

include hn ht in
theorem generator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (generator (seed N) (t N)).gates) :=
  polynomiallyBounded_of_le (generatorGateBound_polynomiallyBounded n t hn ht)
    (fun N => generator_gates_le (seed N) (t N))

include hn ht in
theorem generatorLiteralBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => generatorLiteralBound (n N) (t N)) := by
  have hi := generator_input_polynomiallyBounded n t hn ht
  have ho := generator_output_polynomiallyBounded n t hn ht
  have hg := generatorGateBound_polynomiallyBounded n t hn ht
  unfold generatorLiteralBound
  have hw := polynomiallyBounded_add hi hg
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add hi (polynomiallyBounded_mul hg
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hw)
          (polynomiallyBounded_const 3))))
      (polynomiallyBounded_mul ho (polynomiallyBounded_add hw (polynomiallyBounded_const 2))))
    (polynomiallyBounded_const 3)

include hn ht in
theorem generatorClockBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => generatorClockBound (n N) (t N)) := by
  unfold generatorClockBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 24)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (generator_input_polynomiallyBounded n t hn ht)
      (generatorLiteralBound_polynomiallyBounded n t hn ht)) 2)

include hn ht in
theorem generatorControlBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => generatorControlBound (n N) (t N)) := by
  unfold generatorControlBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 434)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (generatorLiteralBound_polynomiallyBounded n t hn ht)
      (polynomiallyBounded_const 30)) 2)

include hn ht in
/-- One ordinary-input machine is fixed per public index; code bits enter its
tape dynamically. Both its full control and its executed time are polynomial. -/
theorem generator_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (generator (seed N) (t N))).length ≤
        control.eval N ∧
      ∀ c : Code (n N+2) (t N),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (generator (seed N) (t N)))
          (List.ofFn c.serialize.bits)
          (some (List.ofFn (closedCode (seed N) c).serialize.bits)) (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => generator (seed N) (t N))
    (generator_input_polynomiallyBounded n t hn ht)
    (generator_gates_polynomiallyBounded n t seed hn ht)
    (generator_output_polynomiallyBounded n t hn ht)
  refine ⟨clock, control, fun N => ⟨(h N).1, fun c => ?_⟩⟩
  simpa only [generator_eval] using (h N).2 c.serialize.bits

end Family

#print axioms generatorLiteralBound
#print axioms generatorClockBound
#print axioms generatorControlBound
#print axioms generator_literal_le
#print axioms generator_clock_le
#print axioms generator_control_le
#print axioms generator_machine
#print axioms generator_input_polynomiallyBounded
#print axioms generator_output_polynomiallyBounded
#print axioms generatorGateBound_polynomiallyBounded
#print axioms generator_gates_polynomiallyBounded
#print axioms generatorLiteralBound_polynomiallyBounded
#print axioms generatorClockBound_polynomiallyBounded
#print axioms generatorControlBound_polynomiallyBounded
#print axioms generator_family_implementation

end NuSeal.EncodedSourceIOPins
