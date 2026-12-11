import Theoretical.Transfer.Quantum.QuantumOracleBackendRouting
import Theoretical.Transfer.Quantum.QuantumOracleBackendResources

set_option backward.isDefEq.respectTransparency false

/-!
# Flat finite-gate sequential composition

Two primitive programs run in disjoint quantum banks in one instruction list.
The first program's ordinary classical outputs are copied into the second
program's input wires by two NANDs per bit. The unused second bank starts in
zero, and the first bank remains as an unobserved tensor factor during the
second execution. No quantum state is copied or represented by classical bits.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

namespace FlatSequence

/-- Left classical bank, with a parenthesization suited to `Primitive`. -/
def leftWire (a u v : Nat) : Fin (a + u) ↪ Fin (a + (u + v)) where
  toFun i := ⟨i.val, by omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin (a + (u + v)) => k.val) h)

def rightWire (a u v : Nat) : Fin v ↪ Fin (a + (u + v)) where
  toFun i := (i.natAdd u).natAdd a
  inj' := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    change a + (u + i.val) = a + (u + j.val) at this
    omega

theorem wires_disjoint (a u v : Nat) (i : Fin (a + u)) (j : Fin v) :
    leftWire a u v i ≠ rightWire a u v j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = a + (u + j.val) at hv
  omega

theorem initial_left (a u v : Nat) (x : Bits a) (i : Fin (a + u)) :
    Fin.append x (fun _ : Fin (u + v) => false) (leftWire a u v i) =
      Fin.append x (fun _ : Fin u => false) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change Fin.append x (fun _ : Fin (u + v) => false) (j.castAdd (u + v)) = _
    simp
  · change Fin.append x (fun _ : Fin (u + v) => false) ((j.castAdd v).natAdd a) = _
    simp

@[simp] theorem initial_right (a u v : Nat) (x : Bits a) (i : Fin v) :
    Fin.append x (fun _ : Fin (u + v) => false) (rightWire a u v i) = false := by
  exact Fin.append_right _ _ _

variable {a b d : Nat}

abbrev width (p : Primitive a b) (r : Primitive b d) :=
  a + (p.classicalPrivate + (b + r.classicalPrivate))

def leftClassical (p : Primitive a b) (r : Primitive b d) :
    Fin (a + p.classicalPrivate) ↪ Fin (width p r) :=
  leftWire a p.classicalPrivate (b + r.classicalPrivate)

def rightClassical (p : Primitive a b) (r : Primitive b d) :
    Fin (b + r.classicalPrivate) ↪ Fin (width p r) :=
  rightWire a p.classicalPrivate (b + r.classicalPrivate)

def inputClassical (p : Primitive a b) (r : Primitive b d) : Fin b ↪ Fin (width p r) where
  toFun i := rightClassical p r (i.castAdd r.classicalPrivate)
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin (b + r.classicalPrivate) => k.val)
      ((rightClassical p r).injective h))

def outputSource (p : Primitive a b) (r : Primitive b d) : Fin b → Fin (width p r) :=
  fun i => leftClassical p r (p.output i)

def leftCode (p : Primitive a b) (r : Primitive b d) :
    Code (width p r) (joinQ p.quantumExtra r.quantumExtra) :=
  p.code.relabel (leftClassical p r) (leftFrame p.quantumExtra r.quantumExtra).wire

def rightCode (p : Primitive a b) (r : Primitive b d) :
    Code (width p r) (joinQ p.quantumExtra r.quantumExtra) :=
  r.code.relabel (rightClassical p r) (rightFrame p.quantumExtra r.quantumExtra).wire

def code (p : Primitive a b) (r : Primitive b d) :
    Code (width p r) (joinQ p.quantumExtra r.quantumExtra) :=
  (leftCode p r).append
    ((Routing.copyRegister (outputSource p r) (inputClassical p r)).append (rightCode p r))

theorem source_destination_disjoint (p : Primitive a b) (r : Primitive b d)
    (i j : Fin b) : outputSource p r i ≠ inputClassical p r j :=
  wires_disjoint _ _ _ _ _

theorem private_destination_disjoint (p : Primitive a b) (r : Primitive b d)
    (i : Fin r.classicalPrivate) (j : Fin b) :
    rightClassical p r (i.natAdd b) ≠ inputClassical p r j := by
  intro h
  have he := (rightClassical p r).injective h
  have hv := congrArg Fin.val he
  change b + i.val = j.val at hv
  omega

end FlatSequence

/-- A concrete primitive containing the concatenated relocated gate programs
and the actual classical routing instructions. -/
def Primitive.flatSequence {a b d : Nat} (p : Primitive a b) (r : Primitive b d) :
    Primitive a d where
  classicalPrivate := p.classicalPrivate + (b + r.classicalPrivate)
  quantumExtra := joinQ p.quantumExtra r.quantumExtra
  code := FlatSequence.code p r
  output i := FlatSequence.rightClassical p r (r.output i)

@[simp] theorem Primitive.flatSequence_classicalPrivate {a b d : Nat}
    (p : Primitive a b) (r : Primitive b d) :
    (p.flatSequence r).classicalPrivate =
      p.classicalPrivate + (b + r.classicalPrivate) := rfl

@[simp] theorem Primitive.flatSequence_quantumExtra {a b d : Nat}
    (p : Primitive a b) (r : Primitive b d) :
    (p.flatSequence r).quantumExtra = p.quantumExtra + r.quantumExtra + 1 := rfl

@[simp] theorem Primitive.flatSequence_code_length {a b d : Nat}
    (p : Primitive a b) (r : Primitive b d) :
    (p.flatSequence r).code.length = p.code.length + 2 * b + r.code.length := by
  simp [flatSequence, FlatSequence.code, FlatSequence.leftCode, FlatSequence.rightCode,
    Nat.add_assoc]

namespace FlatSequence
variable {a b d : Nat}

theorem initial_framed (p : Primitive a b) (r : Primitive b d) (x : Bits a) :
    Framed (leftClassical p r) (leftFrame p.quantumExtra r.quantumExtra)
      (zeroState r.quantumExtra) (p.initial x) ((p.flatSequence r).initial x) := by
  constructor
  · exact initial_left _ _ _ x
  · exact zeroState_tensor _ _

noncomputable def afterLeft (p : Primitive a b) (r : Primitive b d) (x : Bits a)
    (path : p.code.Trace) :
    Configuration (width p r) (joinQ p.quantumExtra r.quantumExtra) :=
  (leftCode p r).run ((p.flatSequence r).initial x)
    (p.code.traceRelabelEquiv (leftClassical p r)
      (leftFrame p.quantumExtra r.quantumExtra).wire path)

theorem afterLeft_framed (p : Primitive a b) (r : Primitive b d) (x : Bits a)
    (path : p.code.Trace) :
    Framed (leftClassical p r) (leftFrame p.quantumExtra r.quantumExtra)
      (zeroState r.quantumExtra) (p.code.run (p.initial x) path) (afterLeft p r x path) :=
  p.code.run_relabel _ _ _ _ _ (initial_framed p r x) path

theorem afterLeft_right (p : Primitive a b) (r : Primitive b d) (x : Bits a)
    (path : p.code.Trace) (i : Fin (b + r.classicalPrivate)) :
    (afterLeft p r x path).classical (rightClassical p r i) = false := by
  simp only [afterLeft, leftCode]
  rw [Code.relabel_outside]
  · exact initial_right _ _ _ x i
  · intro j
    exact (wires_disjoint _ _ _ j i).symm

noncomputable def afterRouting (p : Primitive a b) (r : Primitive b d) (x : Bits a)
    (path : p.code.Trace) : Configuration (width p r) (joinQ p.quantumExtra r.quantumExtra) :=
  Routing.copyRegisterState (outputSource p r) (inputClassical p r) (afterLeft p r x path)

theorem afterRouting_framed (p : Primitive a b) (r : Primitive b d) (x : Bits a)
    (path : p.code.Trace) :
    Framed (rightClassical p r) (rightFrame p.quantumExtra r.quantumExtra)
      (p.code.run (p.initial x) path).quantum
      (r.initial (p.readOutput (p.code.run (p.initial x) path)))
      (afterRouting p r x path) := by
  have hp := afterLeft_framed p r x path
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change (Routing.copyRegisterState (outputSource p r) (inputClassical p r)
          (afterLeft p r x path)).classical (inputClassical p r j) = _
      rw [Routing.copyRegisterState_classical_destination _ _ _
        (source_destination_disjoint p r)]
      change (afterLeft p r x path).classical (leftClassical p r (p.output j)) = _
      rw [hp.1]
      simp [Primitive.initial, Primitive.readOutput]
    · change (Routing.copyRegisterState (outputSource p r) (inputClassical p r)
          (afterLeft p r x path)).classical (rightClassical p r (j.natAdd b)) = _
      rw [Routing.copyRegisterState_classical_other _ _ _ _
        (private_destination_disjoint p r j)]
      rw [afterLeft_right]
      simp [Primitive.initial]
  · change (Routing.copyRegisterState _ _ _).quantum = _
    rw [Routing.copyRegisterState_quantum, hp.2, tensor_swap]
    rfl

theorem rightCode_expect (p : Primitive a b) (r : Primitive b d) (x : Bits a)
    (path : p.code.Trace) (test : Bits d → ℝ) :
    (rightCode p r).expectOutput (afterRouting p r x path)
        (fun s => test ((p.flatSequence r).readOutput s)) =
      mass (p.code.run (p.initial x) path).quantum *
        (r.law (p.readOutput (p.code.run (p.initial x) path))).expect test := by
  let smallTest : Bits (b + r.classicalPrivate) → ℝ :=
    fun mem => test (fun i => mem (r.output i))
  calc
    _ = r.code.expectClassical
        (r.initial (p.readOutput (p.code.run (p.initial x) path))) smallTest *
          mass (p.code.run (p.initial x) path).quantum :=
      Code.expectClassical_relabel (rightClassical p r)
        (rightFrame p.quantumExtra r.quantumExtra) _ r.code _ _
        (afterRouting_framed p r x path) smallTest
    _ = _ := by
      rw [Primitive.law_expectOutput]
      exact mul_comm _ _

end FlatSequence

/-- Every real test has exactly the sequential Born expectation. -/
theorem Primitive.flatSequence_law_expect {a b d : Nat}
    (p : Primitive a b) (r : Primitive b d) (x : Bits a) (test : Bits d → ℝ) :
    ((p.flatSequence r).law x).expect test =
      ((p.law x).bind r.law).expect test := by
  rw [Primitive.law_expectOutput, expect_bind, p.law_expect]
  change (FlatSequence.code p r).expectOutput ((p.flatSequence r).initial x)
      (fun s => test ((p.flatSequence r).readOutput s)) = _
  rw [FlatSequence.code, Code.expectOutput_append]
  refine (Equiv.sum_comp (p.code.traceRelabelEquiv (FlatSequence.leftClassical p r)
    (leftFrame p.quantumExtra r.quantumExtra).wire)
    (fun path => ((Routing.copyRegister (FlatSequence.outputSource p r)
      (FlatSequence.inputClassical p r)).append (FlatSequence.rightCode p r)).expectOutput
      ((FlatSequence.leftCode p r).run ((p.flatSequence r).initial x) path)
      (fun s => test ((p.flatSequence r).readOutput s)))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro path _
  rw [Routing.copyRegister_append_expectOutput]
  exact FlatSequence.rightCode_expect p r x path test

/-- The resulting law is derived from one flat gate list, with no supplied law
or correctness certificate stored in the primitive. -/
theorem Primitive.flatSequence_law {a b d : Nat}
    (p : Primitive a b) (r : Primitive b d) (x : Bits a) :
    (p.flatSequence r).law x = (p.law x).bind r.law :=
  eq_of_expect_eq _ _ (p.flatSequence_law_expect r x)

/-- Both nonempty quantum banks are present in the flat register. -/
theorem Primitive.flatSequence_quantum_wires {a b d : Nat}
    (p : Primitive a b) (r : Primitive b d) :
    (p.flatSequence r).quantumExtra + 1 =
      (p.quantumExtra + 1) + (r.quantumExtra + 1) := by
  simp only [flatSequence_quantumExtra]
  omega

/-- The exact guard/operation clock includes all routing NANDs and the actual
initialization, output readout, and discard charges of the flat program. -/
theorem Primitive.flatSequence_circuitClock {a b d : Nat}
    (p : Primitive a b) (r : Primitive b d) :
    (p.flatSequence r).circuitClock = p.circuitClock + r.circuitClock + 3 * b := by
  simp only [circuitClock, flatSequence_classicalPrivate, flatSequence_quantumExtra,
    flatSequence_code_length]
  omega

theorem Primitive.dimensions_le_measuredResource {a b : Nat} (p : Primitive a b) :
    a ≤ p.measuredResource ∧ b ≤ p.measuredResource ∧
      p.classicalPrivate ≤ p.measuredResource ∧ p.quantumExtra ≤ p.measuredResource ∧
      p.code.length ≤ p.measuredResource := by
  simp only [measuredResource, circuitClock]
  omega

open WrapperResources

/-- Polynomial resources are closed under the concrete flat compiler, including
the literal sizes derived from its actual code and wire operands. -/
theorem polynomialFamily_flatSequence {inputs middle outputs : Nat → Nat}
    (p : Family inputs middle) (r : Family middle outputs)
    (hp : PolynomialFamily p) (hr : PolynomialFamily r) :
    PolynomialFamily (fun N => (p N).flatSequence (r N)) := by
  have hi : PolynomiallyBounded inputs :=
    polynomiallyBounded_of_le hp (fun N => (p N).dimensions_le_measuredResource.1)
  have hm : PolynomiallyBounded middle :=
    polynomiallyBounded_of_le hp (fun N => (p N).dimensions_le_measuredResource.2.1)
  have ho : PolynomiallyBounded outputs :=
    polynomiallyBounded_of_le hr (fun N => (r N).dimensions_le_measuredResource.2.1)
  have hpc : PolynomiallyBounded (fun N => (p N).classicalPrivate) :=
    polynomiallyBounded_of_le hp (fun N => (p N).dimensions_le_measuredResource.2.2.1)
  have hrc : PolynomiallyBounded (fun N => (r N).classicalPrivate) :=
    polynomiallyBounded_of_le hr (fun N => (r N).dimensions_le_measuredResource.2.2.1)
  have hpq : PolynomiallyBounded (fun N => (p N).quantumExtra) :=
    polynomiallyBounded_of_le hp (fun N => (p N).dimensions_le_measuredResource.2.2.2.1)
  have hrq : PolynomiallyBounded (fun N => (r N).quantumExtra) :=
    polynomiallyBounded_of_le hr (fun N => (r N).dimensions_le_measuredResource.2.2.2.1)
  have hpl : PolynomiallyBounded (fun N => (p N).code.length) :=
    polynomiallyBounded_of_le hp (fun N => (p N).dimensions_le_measuredResource.2.2.2.2)
  have hrl : PolynomiallyBounded (fun N => (r N).code.length) :=
    polynomiallyBounded_of_le hr (fun N => (r N).dimensions_le_measuredResource.2.2.2.2)
  apply polynomialFamily_of_dimensions _ hi ho
  · exact polynomiallyBounded_add hpc (polynomiallyBounded_add hm hrc)
  · exact polynomiallyBounded_add (polynomiallyBounded_add hpq hrq)
      (polynomiallyBounded_const 1)
  · simpa only [Primitive.flatSequence_code_length] using
      polynomiallyBounded_add
        (polynomiallyBounded_add hpl
          (polynomiallyBounded_mul (polynomiallyBounded_const 2) hm)) hrl

/-- The exact nonuniform polynomial finite-gate law class is closed under bind.
This asserts existence of finite circuit families, not their uniform generation. -/
theorem nonuniformPolynomialLaw_bind {inputs middle outputs : Nat → Nat}
    (first : ∀ N, Bits (inputs N) → FiniteRealLaw (Bits (middle N)))
    (second : ∀ N, Bits (middle N) → FiniteRealLaw (Bits (outputs N)))
    (hfirst : NonuniformPolynomialLaw first) (hsecond : NonuniformPolynomialLaw second) :
    NonuniformPolynomialLaw (fun N x => (first N x).bind (second N)) := by
  rcases hfirst with ⟨p, hp, hplaw⟩
  rcases hsecond with ⟨r, hr, hrlaw⟩
  refine ⟨fun N => (p N).flatSequence (r N), polynomialFamily_flatSequence p r hp hr, ?_⟩
  intro N x
  rw [Primitive.flatSequence_law, hplaw N x]
  congr 1
  funext y
  exact hrlaw N y

end NuSeal.QuantumOracleBackend

#print axioms NuSeal.QuantumOracleBackend.Primitive.flatSequence_law
#print axioms NuSeal.QuantumOracleBackend.Primitive.flatSequence_code_length
#print axioms NuSeal.QuantumOracleBackend.Primitive.flatSequence_circuitClock
#print axioms NuSeal.QuantumOracleBackend.polynomialFamily_flatSequence
#print axioms NuSeal.QuantumOracleBackend.nonuniformPolynomialLaw_bind
