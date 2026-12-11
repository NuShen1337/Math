import Theoretical.Circuits.ConcreteFramedVerifierTM2

/-!
# Polynomial resources of the actual framed NAND-machine family

Polynomial bounds on public input, gate, and output counts imply polynomial
bounds on the measured execution clock and the complete serialized finite
control. Inputs are ordinary bit vectors. The circuit program is physically
written by the machine and all callback truth tables and the start label are
charged to its control description.

These are nonuniform machine-family bounds. They neither construct a uniform
circuit generator nor establish cryptographic adversary-class admissibility.
There is no assumed leaf clock or caller-supplied machine realization.
-/
namespace NuSeal.NandMachineFamilyResources
open NandArithmetic WrapperResources

/-- Fixed powers preserve the existing, uniform-in-the-index monomial bound. -/
theorem polynomiallyBounded_pow {f : Nat → Nat}
    (hf : PolynomiallyBounded f) (d : Nat) :
    PolynomiallyBounded (fun N => (f N) ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using polynomiallyBounded_const 1
  | succ d ih =>
    simpa only [pow_succ] using polynomiallyBounded_mul ih hf

/-- The actual serialized circuit literals, including unary addresses. -/
theorem literalSize_polynomiallyBounded {inputs outputs : Nat → Nat}
    (c : ∀ N, Circuit (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs)
    (hg : PolynomiallyBounded (fun N => (c N).gates))
    (ho : PolynomiallyBounded outputs) :
    PolynomiallyBounded (fun N => NandTM2Framing.literalSize (c N)) := by
  apply polynomiallyBounded_of_le (g := fun N =>
    inputs N + (c N).gates * (2 * (inputs N + (c N).gates) + 3) +
      outputs N * (inputs N + (c N).gates + 2) + 3)
  · repeat first
      | assumption
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
      | exact polynomiallyBounded_const _
  · intro N
    exact NandTM2Framing.literalSize_le (c N)

/-- A size envelope derives the actual executed clock, rather than assuming it. -/
theorem totalClock_polynomiallyBounded {inputs outputs : Nat → Nat}
    (c : ∀ N, Circuit (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs)
    (hg : PolynomiallyBounded (fun N => (c N).gates))
    (ho : PolynomiallyBounded outputs) :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock (c N)) := by
  have hl := literalSize_polynomiallyBounded c hi hg ho
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_mul (polynomiallyBounded_const 24)
      (polynomiallyBounded_pow (polynomiallyBounded_add hi hl) 2))
  intro N
  simpa only [List.length_ofFn] using
    NandTM2Framing.totalClock_le (c N) (fun _ => false)

/-- Every control row and complete callback table has a polynomial description. -/
theorem controlDescription_polynomiallyBounded {inputs outputs : Nat → Nat}
    (c : ∀ N, Circuit (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs)
    (hg : PolynomiallyBounded (fun N => (c N).gates))
    (ho : PolynomiallyBounded outputs) :
    PolynomiallyBounded (fun N =>
      (NandTM2Framing.controlDescription (NandTM2Framing.header (inputs N))
        (NandTM2Framing.suffix (c N))).length) := by
  have hl := literalSize_polynomiallyBounded c hi hg ho
  exact polynomiallyBounded_of_le
    (polynomiallyBounded_mul (polynomiallyBounded_const 433)
      (polynomiallyBounded_pow
        (polynomiallyBounded_add hl (polynomiallyBounded_const 30)) 2))
    (fun N => NandTM2Framing.circuit_controlDescription_length_le (c N))

/-- Full measured control, also charging the start label. -/
theorem controlBits_polynomiallyBounded {inputs outputs : Nat → Nat}
    (c : ∀ N, Circuit (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs)
    (hg : PolynomiallyBounded (fun N => (c N).gates))
    (ho : PolynomiallyBounded outputs) :
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits (c N)).length) := by
  have hl := literalSize_polynomiallyBounded c hi hg ho
  exact polynomiallyBounded_of_le
    (polynomiallyBounded_mul (polynomiallyBounded_const 434)
      (polynomiallyBounded_pow
        (polynomiallyBounded_add hl (polynomiallyBounded_const 30)) 2))
    (fun N => ConcreteFramedVerifierTM2.controlBits_bound (c N))

/-- Fixed monomials bound the real raw-input runs and the full control family.
The finite control may depend on N; efficient uniform generation is separate. -/
theorem exists_polynomial_family_implementation {inputs outputs : Nat → Nat}
    (c : ∀ N, Circuit (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs)
    (hg : PolynomiallyBounded (fun N => (c N).gates))
    (ho : PolynomiallyBounded outputs) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (c N)).length ≤ control.eval N ∧
      ∀ x : Fin (inputs N) → Bool,
        Nonempty (Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (c N))
          (List.ofFn x) (some (List.ofFn ((c N).eval x))) (clock.eval N)) := by
  obtain ⟨clock, ht⟩ := totalClock_polynomiallyBounded c hi hg ho
  obtain ⟨control, hc⟩ := controlBits_polynomiallyBounded c hi hg ho
  refine ⟨clock, control, fun N => ⟨hc N, fun x => ?_⟩⟩
  exact ⟨{
    steps := NandTM2Framing.totalClock (c N)
    evals_in_steps := NandTM2Framing.circuit_run (c N) x
    steps_le_m := ht N
  }⟩

end NuSeal.NandMachineFamilyResources
