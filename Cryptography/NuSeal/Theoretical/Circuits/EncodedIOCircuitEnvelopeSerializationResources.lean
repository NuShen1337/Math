import Theoretical.Circuits.EncodedIOCircuitEnvelopeSerialization

set_option backward.isDefEq.respectTransparency false

/-!
# Actual machine resources for fixed-envelope descriptor translation

All dimension and circuit-size hypotheses concern public polynomial budgets.
The clock and full-control bounds are derived from the executed NAND graph;
they are not primitive-adversary admission or assumed serializer interfaces.
-/
namespace NuSeal.EncodedIOCircuitEnvelope
open NandArithmetic UniversalNand WrapperResources NandMachineFamilyResources

set_option maxRecDepth 1024
set_option maxHeartbeats 2000000

attribute [local irreducible] generator generatorGateBound vectorGenerator vectorGeneratorGateBound

def generatorLiteralBound (n t targetN targetT : Nat) : Nat :=
  descriptionBits n t + generatorGateBound n t targetN targetT *
    (2*(descriptionBits n t+generatorGateBound n t targetN targetT)+3) +
    descriptionBits targetN targetT *
      (descriptionBits n t+generatorGateBound n t targetN targetT+2)+3

def generatorClockBound (n t targetN targetT : Nat) : Nat :=
  24*(descriptionBits n t+generatorLiteralBound n t targetN targetT)^2

def generatorControlBound (n t targetN targetT : Nat) : Nat :=
  434*(generatorLiteralBound n t targetN targetT+30)^2

attribute [local irreducible] generatorLiteralBound generatorClockBound generatorControlBound

theorem generator_literal_le {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT : Nat) :
    NandTM2Framing.literalSize (generator seed hN t targetT) ≤
      generatorLiteralBound n t targetN targetT := by
  apply (NandTM2Framing.literalSize_le _).trans
  have hg := generator_gates_le seed hN t targetT
  unfold generatorLiteralBound
  gcongr

theorem generator_clock_le {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT : Nat) :
    NandTM2Framing.totalClock (generator seed hN t targetT) ≤
      generatorClockBound n t targetN targetT := by
  have h := NandTM2Framing.totalClock_le (generator seed hN t targetT) (fun _ => false)
  simp only [List.length_ofFn] at h
  apply h.trans
  unfold generatorClockBound
  gcongr
  exact generator_literal_le seed hN t targetT

theorem generator_control_le {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT : Nat) :
    (ConcreteFramedVerifierTM2.controlBits (generator seed hN t targetT)).length ≤
      generatorControlBound n t targetN targetT := by
  apply (ConcreteFramedVerifierTM2.controlBits_bound _).trans
  unfold generatorControlBound
  gcongr
  exact generator_literal_le seed hN t targetT

/-- Measured raw-tape execution writes the literal native-envelope descriptor. -/
theorem generator_machine {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : t ≤ targetT) (code : Code n t) :
    Nonempty (Turing.TM2OutputsInTime
      (NandTM2Framing.circuitMachine (generator seed hN t targetT))
      (List.ofFn code.serialize.bits)
      (some (List.ofFn (embedCode hN hT code).serialize.bits))
      (generatorClockBound n t targetN targetT)) := by
  have hrun := (NandTM2Framing.outputsInExactTime (generator seed hN t targetT) code.serialize.bits).evals_in_steps
  simp only [NandTM2Framing.outputsInExactTime, generator_eval seed hN hT] at hrun
  exact ⟨{
    steps := NandTM2Framing.totalClock (generator seed hN t targetT)
    evals_in_steps := hrun
    steps_le_m := generator_clock_le seed hN t targetT
  }⟩

def vectorGeneratorLiteralBound (n t targetN targetT count : Nat) : Nat :=
  count*descriptionBits n t + vectorGeneratorGateBound n t targetN targetT count *
    (2*(count*descriptionBits n t+vectorGeneratorGateBound n t targetN targetT count)+3) +
    (count*descriptionBits targetN targetT) *
      (count*descriptionBits n t+vectorGeneratorGateBound n t targetN targetT count+2)+3

def vectorGeneratorClockBound (n t targetN targetT count : Nat) : Nat :=
  24*(count*descriptionBits n t+vectorGeneratorLiteralBound n t targetN targetT count)^2

def vectorGeneratorControlBound (n t targetN targetT count : Nat) : Nat :=
  434*(vectorGeneratorLiteralBound n t targetN targetT count+30)^2

attribute [local irreducible] vectorGeneratorLiteralBound vectorGeneratorClockBound
  vectorGeneratorControlBound

theorem vectorGenerator_literal_le {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT count : Nat) :
    NandTM2Framing.literalSize (vectorGenerator seed hN t targetT count) ≤
      vectorGeneratorLiteralBound n t targetN targetT count := by
  apply (NandTM2Framing.literalSize_le _).trans
  have hg := vectorGenerator_gates_le seed hN t targetT count
  unfold vectorGeneratorLiteralBound
  gcongr

theorem vectorGenerator_clock_le {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT count : Nat) :
    NandTM2Framing.totalClock (vectorGenerator seed hN t targetT count) ≤
      vectorGeneratorClockBound n t targetN targetT count := by
  have h := NandTM2Framing.totalClock_le (vectorGenerator seed hN t targetT count) (fun _ => false)
  simp only [List.length_ofFn] at h
  apply h.trans
  unfold vectorGeneratorClockBound
  gcongr
  exact vectorGenerator_literal_le seed hN t targetT count

theorem vectorGenerator_control_le {n targetN : Nat} (seed : Fin n) (hN : n ≤ targetN)
    (t targetT count : Nat) :
    (ConcreteFramedVerifierTM2.controlBits (vectorGenerator seed hN t targetT count)).length ≤
      vectorGeneratorControlBound n t targetN targetT count := by
  apply (ConcreteFramedVerifierTM2.controlBits_bound _).trans
  unfold vectorGeneratorControlBound
  gcongr
  exact vectorGenerator_literal_le seed hN t targetT count

/-- Every descriptor in the packed vector is translated in the original order. -/
theorem vectorGenerator_machine {n t targetN targetT count : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : t ≤ targetT) (cs : Fin count → Code n t) :
    Nonempty (Turing.TM2OutputsInTime
      (NandTM2Framing.circuitMachine (vectorGenerator seed hN t targetT count))
      (List.ofFn (EncodedSourceIOPins.codeVectorBits cs))
      (some (List.ofFn (EncodedSourceIOPins.codeVectorBits (fun i => embedCode hN hT (cs i)))))
      (vectorGeneratorClockBound n t targetN targetT count)) := by
  have hrun := (NandTM2Framing.outputsInExactTime (vectorGenerator seed hN t targetT count)
    (EncodedSourceIOPins.codeVectorBits cs)).evals_in_steps
  simp only [NandTM2Framing.outputsInExactTime, vectorGenerator_eval seed hN hT] at hrun
  exact ⟨{
    steps := NandTM2Framing.totalClock (vectorGenerator seed hN t targetT count)
    evals_in_steps := hrun
    steps_le_m := vectorGenerator_clock_le seed hN t targetT count
  }⟩

/-- Quadratic one-hot descriptor lengths for any public polynomial dimensions. -/
theorem descriptionBits_polynomiallyBounded (n t : Nat → Nat)
    (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (fun N => descriptionBits (n N) (t N)) := by
  simp_rw [descriptionBits_polynomial]
  exact polynomiallyBounded_mul
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) ht)
      (polynomiallyBounded_const 1)) (polynomiallyBounded_add hn ht)

section Family
variable (n t targetN targetT : Nat → Nat) (seed : ∀ N, Fin (n N))
  (hN : ∀ N, n N ≤ targetN N)
  (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t)
  (htargetN : PolynomiallyBounded targetN) (htargetT : PolynomiallyBounded targetT)

include hn ht htargetN htargetT in
theorem generatorGateBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => generatorGateBound (n N) (t N) (targetN N) (targetT N)) := by
  have hr := polynomiallyBounded_add
    (polynomiallyBounded_add ht (polynomiallyBounded_const 1))
    (polynomiallyBounded_mul
      (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) ht)
        (polynomiallyBounded_const 1))
      (polynomiallyBounded_add htargetN ht))
  have he := polynomiallyBounded_mul (polynomiallyBounded_add hn ht) (polynomiallyBounded_const 5)
  have ho := polynomiallyBounded_mul
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) htargetT)
      (polynomiallyBounded_const 1))
    (polynomiallyBounded_add htargetN htargetT)
  have hp := polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 5) ht)
    (polynomiallyBounded_const 10)
  unfold generatorGateBound
  exact polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_const 6) (polynomiallyBounded_mul hr he))
    (polynomiallyBounded_mul ho hp)

include hn ht htargetN htargetT in
theorem generator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (generator (seed N) (hN N) (t N) (targetT N)).gates) :=
  polynomiallyBounded_of_le
    (generatorGateBound_polynomiallyBounded n t targetN targetT hn ht htargetN htargetT)
    (fun N => generator_gates_le (seed N) (hN N) (t N) (targetT N))

include hn ht htargetN htargetT in
theorem generatorLiteralBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => generatorLiteralBound (n N) (t N) (targetN N) (targetT N)) := by
  have hi := descriptionBits_polynomiallyBounded n t hn ht
  have ho := descriptionBits_polynomiallyBounded targetN targetT htargetN htargetT
  have hg := generatorGateBound_polynomiallyBounded n t targetN targetT hn ht htargetN htargetT
  have hw := polynomiallyBounded_add hi hg
  unfold generatorLiteralBound
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add hi (polynomiallyBounded_mul hg
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hw)
          (polynomiallyBounded_const 3))))
      (polynomiallyBounded_mul ho (polynomiallyBounded_add hw (polynomiallyBounded_const 2))))
    (polynomiallyBounded_const 3)

include hn ht htargetN htargetT in
theorem generatorClockBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => generatorClockBound (n N) (t N) (targetN N) (targetT N)) := by
  unfold generatorClockBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 24)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (descriptionBits_polynomiallyBounded n t hn ht)
      (generatorLiteralBound_polynomiallyBounded n t targetN targetT hn ht htargetN htargetT)) 2)

include hn ht htargetN htargetT in
theorem generatorControlBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => generatorControlBound (n N) (t N) (targetN N) (targetT N)) := by
  unfold generatorControlBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 434)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (generatorLiteralBound_polynomiallyBounded n t targetN targetT hn ht htargetN htargetT)
      (polynomiallyBounded_const 30)) 2)

include hn ht htargetN htargetT in
/-- One fixed machine per public index translates all legal code descriptors. -/
theorem generator_family_implementation (hT : ∀ N, t N ≤ targetT N) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (generator (seed N) (hN N) (t N) (targetT N))).length ≤
        control.eval N ∧
      ∀ code : Code (n N) (t N),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (generator (seed N) (hN N) (t N) (targetT N)))
          (List.ofFn code.serialize.bits)
          (some (List.ofFn (embedCode (hN N) (hT N) code).serialize.bits)) (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => generator (seed N) (hN N) (t N) (targetT N))
    (descriptionBits_polynomiallyBounded n t hn ht)
    (generator_gates_polynomiallyBounded n t targetN targetT seed hN hn ht htargetN htargetT)
    (descriptionBits_polynomiallyBounded targetN targetT htargetN htargetT)
  refine ⟨clock, control, fun N => ⟨(h N).1, fun code => ?_⟩⟩
  simpa only [generator_eval (seed N) (hN N) (hT N)] using (h N).2 code.serialize.bits

variable (count : Nat → Nat) (hcount : PolynomiallyBounded count)

include hn ht htargetN htargetT hcount in
theorem vectorGeneratorGateBound_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      vectorGeneratorGateBound (n N) (t N) (targetN N) (targetT N) (count N)) := by
  unfold vectorGeneratorGateBound
  exact polynomiallyBounded_mul (polynomiallyBounded_mul hcount
    (descriptionBits_polynomiallyBounded targetN targetT htargetN htargetT))
    (generatorGateBound_polynomiallyBounded n t targetN targetT hn ht htargetN htargetT)

include hn ht htargetN htargetT hcount in
theorem vectorGenerator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (vectorGenerator (seed N) (hN N) (t N) (targetT N) (count N)).gates) :=
  polynomiallyBounded_of_le
    (vectorGeneratorGateBound_polynomiallyBounded n t targetN targetT hn ht htargetN htargetT count hcount)
    (fun N => vectorGenerator_gates_le (seed N) (hN N) (t N) (targetT N) (count N))

include hn ht htargetN htargetT hcount in
theorem vectorGeneratorLiteralBound_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      vectorGeneratorLiteralBound (n N) (t N) (targetN N) (targetT N) (count N)) := by
  have hi := polynomiallyBounded_mul hcount (descriptionBits_polynomiallyBounded n t hn ht)
  have ho := polynomiallyBounded_mul hcount
    (descriptionBits_polynomiallyBounded targetN targetT htargetN htargetT)
  have hg := vectorGeneratorGateBound_polynomiallyBounded
    n t targetN targetT hn ht htargetN htargetT count hcount
  have hw := polynomiallyBounded_add hi hg
  unfold vectorGeneratorLiteralBound
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add hi (polynomiallyBounded_mul hg
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hw)
          (polynomiallyBounded_const 3))))
      (polynomiallyBounded_mul ho (polynomiallyBounded_add hw (polynomiallyBounded_const 2))))
    (polynomiallyBounded_const 3)

include hn ht htargetN htargetT hcount in
theorem vectorGeneratorClockBound_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      vectorGeneratorClockBound (n N) (t N) (targetN N) (targetT N) (count N)) := by
  unfold vectorGeneratorClockBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 24)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (polynomiallyBounded_mul hcount (descriptionBits_polynomiallyBounded n t hn ht))
      (vectorGeneratorLiteralBound_polynomiallyBounded
        n t targetN targetT hn ht htargetN htargetT count hcount)) 2)

include hn ht htargetN htargetT hcount in
theorem vectorGeneratorControlBound_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      vectorGeneratorControlBound (n N) (t N) (targetN N) (targetT N) (count N)) := by
  unfold vectorGeneratorControlBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 434)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (vectorGeneratorLiteralBound_polynomiallyBounded
        n t targetN targetT hn ht htargetN htargetT count hcount)
      (polynomiallyBounded_const 30)) 2)

include hn ht htargetN htargetT hcount in
/-- Full vector serialization, measured raw execution, and complete finite
control are polynomial when all public dimensions are polynomial. -/
theorem vectorGenerator_family_implementation (hT : ∀ N, t N ≤ targetT N) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (vectorGenerator (seed N) (hN N) (t N) (targetT N) (count N))).length ≤ control.eval N ∧
      ∀ cs : Fin (count N) → Code (n N) (t N),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine
            (vectorGenerator (seed N) (hN N) (t N) (targetT N) (count N)))
          (List.ofFn (EncodedSourceIOPins.codeVectorBits cs))
          (some (List.ofFn (EncodedSourceIOPins.codeVectorBits
            (fun i => embedCode (hN N) (hT N) (cs i))))) (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => vectorGenerator (seed N) (hN N) (t N) (targetT N) (count N))
    (polynomiallyBounded_mul hcount (descriptionBits_polynomiallyBounded n t hn ht))
    (vectorGenerator_gates_polynomiallyBounded
      n t targetN targetT seed hN hn ht htargetN htargetT count hcount)
    (polynomiallyBounded_mul hcount
      (descriptionBits_polynomiallyBounded targetN targetT htargetN htargetT))
  refine ⟨clock, control, fun N => ⟨(h N).1, fun cs => ?_⟩⟩
  simpa only [vectorGenerator_eval (seed N) (hN N) (hT N)] using
    (h N).2 (EncodedSourceIOPins.codeVectorBits cs)

end Family

#print axioms generatorLiteralBound
#print axioms generatorClockBound
#print axioms generatorControlBound
#print axioms generator_literal_le
#print axioms generator_clock_le
#print axioms generator_control_le
#print axioms generator_machine
#print axioms vectorGeneratorLiteralBound
#print axioms vectorGeneratorClockBound
#print axioms vectorGeneratorControlBound
#print axioms vectorGenerator_literal_le
#print axioms vectorGenerator_clock_le
#print axioms vectorGenerator_control_le
#print axioms vectorGenerator_machine
#print axioms descriptionBits_polynomiallyBounded
#print axioms generatorGateBound_polynomiallyBounded
#print axioms generator_gates_polynomiallyBounded
#print axioms generatorLiteralBound_polynomiallyBounded
#print axioms generatorClockBound_polynomiallyBounded
#print axioms generatorControlBound_polynomiallyBounded
#print axioms generator_family_implementation
#print axioms vectorGeneratorGateBound_polynomiallyBounded
#print axioms vectorGenerator_gates_polynomiallyBounded
#print axioms vectorGeneratorLiteralBound_polynomiallyBounded
#print axioms vectorGeneratorClockBound_polynomiallyBounded
#print axioms vectorGeneratorControlBound_polynomiallyBounded
#print axioms vectorGenerator_family_implementation

end NuSeal.EncodedIOCircuitEnvelope
