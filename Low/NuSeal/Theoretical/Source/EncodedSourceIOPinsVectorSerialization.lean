import Theoretical.Source.EncodedSourceIOPinsSerializationResources

set_option backward.isDefEq.respectTransparency false

/-!
# Executed pin closure for a packed finite vector of code descriptors

Coordinates retain their original order. Each code receives exactly the same
three-gate pin prefix, and every input descriptor bit is ordinary machine data.
The finite output-bit bundle explicitly charges every copy of the scalar
generator. It also covers the output-first `1+o` vector used by full GC code.
-/
namespace NuSeal.EncodedSourceIOPins
open NandArithmetic UniversalNand WrapperResources NandMachineFamilyResources
open scoped BigOperators

set_option maxRecDepth 1024
set_option maxHeartbeats 2000000

attribute [local irreducible] generator generatorGateBound generatorLiteralBound

/-- Fixed row-major packing, including every selector of every output code. -/
def codeVectorBits {n t count : Nat} (cs : Fin count → Code n t) :
    Fin (count*descriptionBits n t) → Bool :=
  fun i => (cs (finProdFinEquiv.symm i).1).serialize.bits (finProdFinEquiv.symm i).2

@[simp] theorem codeVectorBits_slot {n t count : Nat} (cs : Fin count → Code n t)
    (i : Fin count) (j : Fin (descriptionBits n t)) :
    codeVectorBits cs (finProdFinEquiv (i,j)) = (cs i).serialize.bits j := by
  simp [codeVectorBits]

/-- Every output bit is computed by a real scalar generator on its input block. -/
def vectorGenerator {n : Nat} (seed : Fin n) (t count : Nat) :
    Circuit (count*descriptionBits (n+2) t) (count*descriptionBits n (3+t)) :=
  Circuit.bundle (fun i =>
    ((generator seed t).relabel
      (fun j => finProdFinEquiv ((finProdFinEquiv.symm i).1,j))).mapOutput
      (fun _ => (finProdFinEquiv.symm i).2))

/-- Bit-for-bit equality for the entire packed code vector. -/
theorem vectorGenerator_eval {n t count : Nat} (seed : Fin n)
    (cs : Fin count → Code (n+2) t) :
    (vectorGenerator seed t count).eval (codeVectorBits cs) =
      codeVectorBits (fun i => closedCode seed (cs i)) := by
  funext i
  simp only [vectorGenerator, Circuit.eval_bundle, Circuit.eval_mapOutput,
    Circuit.eval_relabel, Function.comp_apply]
  have hread : codeVectorBits cs ∘
      (fun j => finProdFinEquiv ((finProdFinEquiv.symm i).1,j)) =
        (cs (finProdFinEquiv.symm i).1).serialize.bits := by
    funext j
    exact codeVectorBits_slot cs _ j
  rw [hread, generator_eval]
  rfl

theorem vectorGenerator_gates {n : Nat} (seed : Fin n) (t count : Nat) :
    (vectorGenerator seed t count).gates =
      count*descriptionBits n (3+t)*(generator seed t).gates := by
  simp [vectorGenerator]

def vectorGeneratorGateBound (n t count : Nat) : Nat :=
  count*descriptionBits n (3+t)*generatorGateBound n t

theorem vectorGenerator_gates_le {n : Nat} (seed : Fin n) (t count : Nat) :
    (vectorGenerator seed t count).gates ≤ vectorGeneratorGateBound n t count := by
  rw [vectorGenerator_gates]
  exact Nat.mul_le_mul_left _ (generator_gates_le seed t)

attribute [local irreducible] vectorGenerator vectorGeneratorGateBound

def vectorGeneratorLiteralBound (n t count : Nat) : Nat :=
  count*descriptionBits (n+2) t + vectorGeneratorGateBound n t count *
    (2*(count*descriptionBits (n+2) t+vectorGeneratorGateBound n t count)+3) +
    (count*descriptionBits n (3+t)) *
      (count*descriptionBits (n+2) t+vectorGeneratorGateBound n t count+2)+3

def vectorGeneratorClockBound (n t count : Nat) : Nat :=
  24*(count*descriptionBits (n+2) t+vectorGeneratorLiteralBound n t count)^2

def vectorGeneratorControlBound (n t count : Nat) : Nat :=
  434*(vectorGeneratorLiteralBound n t count+30)^2

attribute [local irreducible] vectorGeneratorLiteralBound vectorGeneratorClockBound
  vectorGeneratorControlBound

theorem vectorGenerator_literal_le {n : Nat} (seed : Fin n) (t count : Nat) :
    NandTM2Framing.literalSize (vectorGenerator seed t count) ≤
      vectorGeneratorLiteralBound n t count := by
  apply (NandTM2Framing.literalSize_le _).trans
  have hg := vectorGenerator_gates_le seed t count
  unfold vectorGeneratorLiteralBound
  gcongr

theorem vectorGenerator_clock_le {n : Nat} (seed : Fin n) (t count : Nat) :
    NandTM2Framing.totalClock (vectorGenerator seed t count) ≤
      vectorGeneratorClockBound n t count := by
  have h := NandTM2Framing.totalClock_le (vectorGenerator seed t count) (fun _ => false)
  simp only [List.length_ofFn] at h
  apply h.trans
  unfold vectorGeneratorClockBound
  gcongr
  exact vectorGenerator_literal_le seed t count

theorem vectorGenerator_control_le {n : Nat} (seed : Fin n) (t count : Nat) :
    (ConcreteFramedVerifierTM2.controlBits (vectorGenerator seed t count)).length ≤
      vectorGeneratorControlBound n t count := by
  apply (ConcreteFramedVerifierTM2.controlBits_bound _).trans
  unfold vectorGeneratorControlBound
  gcongr
  exact vectorGenerator_literal_le seed t count

/-- Raw tape execution produces all closed code descriptors in the same order. -/
theorem vectorGenerator_machine {n t count : Nat} (seed : Fin n)
    (cs : Fin count → Code (n+2) t) :
    Nonempty (Turing.TM2OutputsInTime
      (NandTM2Framing.circuitMachine (vectorGenerator seed t count))
      (List.ofFn (codeVectorBits cs))
      (some (List.ofFn (codeVectorBits (fun i => closedCode seed (cs i)))))
      (vectorGeneratorClockBound n t count)) := by
  have hrun := (NandTM2Framing.outputsInExactTime (vectorGenerator seed t count) (codeVectorBits cs)).evals_in_steps
  simp only [NandTM2Framing.outputsInExactTime, vectorGenerator_eval] at hrun
  exact ⟨{
    steps := NandTM2Framing.totalClock (vectorGenerator seed t count)
    evals_in_steps := hrun
    steps_le_m := vectorGenerator_clock_le seed t count
  }⟩

section Family
variable (n t count : Nat → Nat) (seed : ∀ N, Fin (n N))
  (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t)
  (hcount : PolynomiallyBounded count)

include hn ht hcount in
theorem vectorGenerator_input_polynomiallyBounded :
    PolynomiallyBounded (fun N => count N*descriptionBits (n N+2) (t N)) :=
  polynomiallyBounded_mul hcount (generator_input_polynomiallyBounded n t hn ht)

include hn ht hcount in
theorem vectorGenerator_output_polynomiallyBounded :
    PolynomiallyBounded (fun N => count N*descriptionBits (n N) (3+t N)) :=
  polynomiallyBounded_mul hcount (generator_output_polynomiallyBounded n t hn ht)

include hn ht hcount in
theorem vectorGeneratorGateBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => vectorGeneratorGateBound (n N) (t N) (count N)) := by
  unfold vectorGeneratorGateBound
  exact polynomiallyBounded_mul
    (vectorGenerator_output_polynomiallyBounded n t count hn ht hcount)
    (generatorGateBound_polynomiallyBounded n t hn ht)

include hn ht hcount in
theorem vectorGenerator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (vectorGenerator (seed N) (t N) (count N)).gates) :=
  polynomiallyBounded_of_le (vectorGeneratorGateBound_polynomiallyBounded n t count hn ht hcount)
    (fun N => vectorGenerator_gates_le (seed N) (t N) (count N))

include hn ht hcount in
theorem vectorGeneratorLiteralBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => vectorGeneratorLiteralBound (n N) (t N) (count N)) := by
  have hi := vectorGenerator_input_polynomiallyBounded n t count hn ht hcount
  have ho := vectorGenerator_output_polynomiallyBounded n t count hn ht hcount
  have hg := vectorGeneratorGateBound_polynomiallyBounded n t count hn ht hcount
  have hw := polynomiallyBounded_add hi hg
  unfold vectorGeneratorLiteralBound
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add hi (polynomiallyBounded_mul hg
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hw)
          (polynomiallyBounded_const 3))))
      (polynomiallyBounded_mul ho (polynomiallyBounded_add hw (polynomiallyBounded_const 2))))
    (polynomiallyBounded_const 3)

include hn ht hcount in
theorem vectorGeneratorClockBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => vectorGeneratorClockBound (n N) (t N) (count N)) := by
  unfold vectorGeneratorClockBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 24)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (vectorGenerator_input_polynomiallyBounded n t count hn ht hcount)
      (vectorGeneratorLiteralBound_polynomiallyBounded n t count hn ht hcount)) 2)

include hn ht hcount in
theorem vectorGeneratorControlBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => vectorGeneratorControlBound (n N) (t N) (count N)) := by
  unfold vectorGeneratorControlBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 434)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (vectorGeneratorLiteralBound_polynomiallyBounded n t count hn ht hcount)
      (polynomiallyBounded_const 30)) 2)

include hn ht hcount in
/-- Polynomial actual execution and complete finite control for all vector code
bits supplied dynamically to the fixed public-index machine. -/
theorem vectorGenerator_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (vectorGenerator (seed N) (t N) (count N))).length ≤
        control.eval N ∧
      ∀ cs : Fin (count N) → Code (n N+2) (t N),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (vectorGenerator (seed N) (t N) (count N)))
          (List.ofFn (codeVectorBits cs))
          (some (List.ofFn (codeVectorBits (fun i => closedCode (seed N) (cs i)))))
          (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => vectorGenerator (seed N) (t N) (count N))
    (vectorGenerator_input_polynomiallyBounded n t count hn ht hcount)
    (vectorGenerator_gates_polynomiallyBounded n t count seed hn ht hcount)
    (vectorGenerator_output_polynomiallyBounded n t count hn ht hcount)
  refine ⟨clock, control, fun N => ⟨(h N).1, fun cs => ?_⟩⟩
  simpa only [vectorGenerator_eval] using (h N).2 (codeVectorBits cs)

end Family

#print axioms codeVectorBits
#print axioms codeVectorBits_slot
#print axioms vectorGenerator
#print axioms vectorGenerator_eval
#print axioms vectorGenerator_gates
#print axioms vectorGeneratorGateBound
#print axioms vectorGenerator_gates_le
#print axioms vectorGeneratorLiteralBound
#print axioms vectorGeneratorClockBound
#print axioms vectorGeneratorControlBound
#print axioms vectorGenerator_literal_le
#print axioms vectorGenerator_clock_le
#print axioms vectorGenerator_control_le
#print axioms vectorGenerator_machine
#print axioms vectorGenerator_input_polynomiallyBounded
#print axioms vectorGenerator_output_polynomiallyBounded
#print axioms vectorGeneratorGateBound_polynomiallyBounded
#print axioms vectorGenerator_gates_polynomiallyBounded
#print axioms vectorGeneratorLiteralBound_polynomiallyBounded
#print axioms vectorGeneratorClockBound_polynomiallyBounded
#print axioms vectorGeneratorControlBound_polynomiallyBounded
#print axioms vectorGenerator_family_implementation

end NuSeal.EncodedSourceIOPins
