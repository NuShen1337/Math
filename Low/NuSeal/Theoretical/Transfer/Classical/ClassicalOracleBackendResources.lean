import Theoretical.Transfer.Classical.ClassicalOracleBackend
import Theoretical.Circuits.NandMachineFamilyResources

set_option backward.isDefEq.respectTransparency false

/-!
# Measured classical algorithm families

The backend runs an actual deterministic Boolean TM2 on original input bits
and explicit fair bits. Its circuit bytes are physically written by finite
control; all callback tables and the start label are charged. Polynomiality
means a single monomial chosen before the family index, not a different bound
for every fixed input length. This is a nonuniform classical class only.
-/
namespace NuSeal.ClassicalOracleBackend
open EncodedOracleDAG FiniteRealLaw WrapperResources

variable {σ : Signature}

theorem compile_wires (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) :
    (compile impl c).wires = n + randomness impl c + gateCount impl c.program := by
  have h := (compile impl c).program.wire_count
  change (compile impl c).wires = n + randomness impl c + (compile impl c).gates at h
  rwa [gates_compile] at h

/-- Exact physical execution for every raw input and raw tape. -/
def outputsInTime (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) (x : Bits n)
    (tape : Bits (randomness impl c)) :
    Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (compile impl c))
      (List.ofFn (Fin.append x tape))
      (some (List.ofFn ((compile impl c).eval (Fin.append x tape))))
      (24 * (n + randomness impl c + NandTM2Framing.literalSize (compile impl c)) ^ 2) := by
  simpa only [List.length_ofFn, randomness] using
    NandTM2Framing.outputsInTime (compile impl c) (Fin.append x tape)

theorem literalSize_compile_le (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) :
    NandTM2Framing.literalSize (compile impl c) ≤
      n + randomness impl c + gateCount impl c.program *
        (2 * (n + randomness impl c + gateCount impl c.program) + 3) +
      m * (n + randomness impl c + gateCount impl c.program + 2) + 3 := by
  simpa only [randomness, gates_compile] using NandTM2Framing.literalSize_le (compile impl c)

theorem controlBits_compile_le (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) :
    (ConcreteFramedVerifierTM2.controlBits (compile impl c)).length ≤
      434 * (NandTM2Framing.literalSize (compile impl c) + 30) ^ 2 :=
  ConcreteFramedVerifierTM2.controlBits_bound _

/-- All data, stored wires, output, literal code, complete control/advice, and
the actual executed clock. No source-level controller budget is accepted. -/
noncomputable def measuredResource {n m : Nat} (p : Primitive n m) : Nat :=
  n + p.coins + m + p.circuit.gates + p.circuit.wires +
    NandTM2Framing.literalSize p.circuit +
    (ConcreteFramedVerifierTM2.controlBits p.circuit).length +
    NandTM2Framing.totalClock p.circuit

/-- A family may have index-dependent advice, but every member is actual NAND syntax. -/
abbrev Family (inputs outputs : Nat → Nat) := ∀ N, Primitive (inputs N) (outputs N)

/-- The quantifier order forbids choosing a new polynomial after fixing N. -/
def PolynomialFamily {inputs outputs : Nat → Nat} (f : Family inputs outputs) : Prop :=
  ∃ bound : Monomial, ∀ N, measuredResource (f N) ≤ bound.eval N

/-- A classical law is admitted only through an actual bounded NAND family.
An arbitrary finite real law, or a quantum state channel, is not admitted by
its type alone. This definition makes no uniform circuit-generation claim. -/
def NonuniformPolynomialLaw {inputs outputs : Nat → Nat}
    (law : ∀ N, Bits (inputs N) → FiniteRealLaw (Bits (outputs N))) : Prop :=
  ∃ f : Family inputs outputs, PolynomialFamily f ∧ ∀ N x, (f N).law x = law N x

theorem polynomialFamily_of_dimensions {inputs outputs : Nat → Nat}
    (f : Family inputs outputs)
    (hi : PolynomiallyBounded inputs)
    (hr : PolynomiallyBounded (fun N => (f N).coins))
    (ho : PolynomiallyBounded outputs)
    (hg : PolynomiallyBounded (fun N => (f N).circuit.gates)) : PolynomialFamily f := by
  have hraw := polynomiallyBounded_add hi hr
  have hw : PolynomiallyBounded (fun N => (f N).circuit.wires) := by
    have h := polynomiallyBounded_add hraw hg
    apply polynomiallyBounded_of_le h
    intro N
    exact (f N).circuit.program.wire_count.le
  have hl := NandMachineFamilyResources.literalSize_polynomiallyBounded
    (fun N => (f N).circuit) hraw hg ho
  have hc := NandMachineFamilyResources.controlBits_polynomiallyBounded
    (fun N => (f N).circuit) hraw hg ho
  have ht := NandMachineFamilyResources.totalClock_polynomiallyBounded
    (fun N => (f N).circuit) hraw hg ho
  exact polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_add
        (polynomiallyBounded_add hraw ho) hg) hw) hl) hc) ht

/-- Membership guarantees measured physical execution for the same actual circuits. -/
theorem PolynomialFamily.physical {inputs outputs : Nat → Nat}
    {f : Family inputs outputs} (hf : PolynomialFamily f) :
    ∃ bound : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (f N).circuit).length ≤ bound.eval N ∧
      ∀ x : Bits (inputs N), ∀ tape : Bits (f N).coins,
        Nonempty (Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (f N).circuit)
          (List.ofFn (Fin.append x tape))
          (some (List.ofFn ((f N).run x tape))) (bound.eval N)) := by
  obtain ⟨bound, hb⟩ := hf
  refine ⟨bound, fun N => ⟨?_, fun x tape => ?_⟩⟩
  · have h := hb N
    dsimp [measuredResource] at h
    omega
  · refine ⟨{
      steps := NandTM2Framing.totalClock (f N).circuit
      evals_in_steps := NandTM2Framing.circuit_run (f N).circuit (Fin.append x tape)
      steps_le_m := ?_
    }⟩
    have h := hb N
    dsimp [measuredResource] at h
    omega

def compiledPrimitive (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) : Primitive n m where
  coins := randomness impl c
  circuit := compile impl c

@[simp] theorem compiledPrimitive_law (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) (x : Bits n) :
    (compiledPrimitive impl c).law x = c.eval (semantics impl) x := outputLaw_eq impl c x

/-- Gate/tape bounds are on the actual primitive implementations and source
constructors. Machine time, wire storage, literal code and all advice follow. -/
theorem compiled_polynomialFamily {sig : Nat → Signature} {inputs outputs : Nat → Nat}
    (impl : ∀ N, Implementation (sig N))
    (c : ∀ N, EncodedOracleDAG.Circuit (sig N) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hconst : PolynomiallyBounded (fun N => (c N).program.constants))
    (hnand : PolynomiallyBounded (fun N => (c N).program.gates))
    (hcoins : PolynomiallyBounded (fun N =>
      (c N).program.oracleCost (fun op => (impl N op).coins)))
    (hprimitive : PolynomiallyBounded (fun N => (c N).program.oracleCost
      (fun op => (impl N op).circuit.gates + 2 * (sig N).outputArity op))) :
    PolynomialFamily (fun N => compiledPrimitive (impl N) (c N)) := by
  have hr : PolynomiallyBounded (fun N => (compiledPrimitive (impl N) (c N)).coins) :=
    polynomiallyBounded_add (polynomiallyBounded_const 1) hcoins
  apply polynomialFamily_of_dimensions _ hi hr ho
  have hg : PolynomiallyBounded (fun N => gateCount (impl N) (c N).program) :=
    polynomiallyBounded_of_le
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_const 3) hconst) hnand)
        hprimitive)
      (fun N => gateCount_le (impl N) (c N).program)
  simpa only [compiledPrimitive, gates_compile] using hg

theorem compiled_law_admissible {sig : Nat → Signature} {inputs outputs : Nat → Nat}
    (impl : ∀ N, Implementation (sig N))
    (c : ∀ N, EncodedOracleDAG.Circuit (sig N) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hconst : PolynomiallyBounded (fun N => (c N).program.constants))
    (hnand : PolynomiallyBounded (fun N => (c N).program.gates))
    (hcoins : PolynomiallyBounded (fun N =>
      (c N).program.oracleCost (fun op => (impl N op).coins)))
    (hprimitive : PolynomiallyBounded (fun N => (c N).program.oracleCost
      (fun op => (impl N op).circuit.gates + 2 * (sig N).outputArity op))) :
    NonuniformPolynomialLaw (fun N => (c N).eval (semantics (impl N))) := by
  exact ⟨fun N => compiledPrimitive (impl N) (c N),
    compiled_polynomialFamily impl c hi ho hconst hnand hcoins hprimitive,
    fun N x => compiledPrimitive_law (impl N) (c N) x⟩

end NuSeal.ClassicalOracleBackend
