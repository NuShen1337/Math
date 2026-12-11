import Theoretical.Probability.FixedWeightTM2
import Theoretical.Circuits.NandMachineFamilyResourcesGenerated

/-! Uniform polynomial envelopes for the nonuniform, original fixed-weight
machine family. Only the existing compiler dimension envelope is required;
the gate, literal, true transition-clock, and complete-control bounds are
proved from the actual graphs. A uniform binomial table generator is separate. -/
namespace NuSeal.FixedWeightTM2
open NandArithmetic FixedWeightCircuit InnerMatrixScheme WrapperResources
open NandMachineFamilyResources

/-- Public tape/output dimensions suffice for a polynomial NAND family. -/
theorem fixed_gates_polynomiallyBounded (n M H : Nat → Nat) (seed : ∀ N, Fin (n N))
    (hn : PolynomiallyBounded n) (hm : PolynomiallyBounded M) :
    PolynomiallyBounded (fun N => (fixedCircuit (seed N) (M N) (H N)).gates) := by
  simp_rw [fixedCircuit_gates, gateBudget]
  have hm1 := polynomiallyBounded_add hm (polynomiallyBounded_const 1)
  have hm2 := polynomiallyBounded_add hm (polynomiallyBounded_const 2)
  exact polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_const 8)
      (polynomiallyBounded_mul hn
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_const 48) hm2)
          (polynomiallyBounded_const 2))))
    (polynomiallyBounded_mul hm
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_const 192) (polynomiallyBounded_pow hm1 2))
          (polynomiallyBounded_mul (polynomiallyBounded_const 256) hm1))
        (polynomiallyBounded_const 26)))

/-- Original compiler dimensions bound the rank tape and fixed-weight vector. -/
theorem compiler_widths_polynomiallyBounded (p : Nat → Compiler.Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    PolynomiallyBounded (fun N => (Config.ofCompiler (p N)).rankWidth) ∧
    PolynomiallyBounded (fun N => (Config.ofCompiler (p N)).m) := by
  have hb := polynomiallyBounded_of_le hn (fun N => parameter_b_le_n (p N))
  have hm : PolynomiallyBounded (fun N => (Config.ofCompiler (p N)).m) := by
    change PolynomiallyBounded (fun N => (p N).n * (2 * (p N).b + 5 + 4))
    exact polynomiallyBounded_mul hn
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb)
          (polynomiallyBounded_const 5))
        (polynomiallyBounded_const 4))
  refine ⟨polynomiallyBounded_of_le ?_ (fun N => rankWidth_le (Config.ofCompiler (p N))), hm⟩
  exact polynomiallyBounded_add (polynomiallyBounded_add hm (polynomiallyBounded_const 1))
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hn)

theorem compiler_gates_polynomiallyBounded (p : Nat → Compiler.Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    PolynomiallyBounded (fun N => (compilerCircuit (p N)).gates) := by
  obtain ⟨hi, ho⟩ := compiler_widths_polynomiallyBounded p hn
  exact fixed_gates_polynomiallyBounded
    (fun N => (Config.ofCompiler (p N)).rankWidth)
    (fun N => (Config.ofCompiler (p N)).m)
    (fun N => (Config.ofCompiler (p N)).h)
    (fun N => ⟨0, rankWidth_pos _ (Compiler.parameter_n_pos (p N))⟩) hi ho

/-- Actual transition time and complete start-label/control-table descriptions. -/
theorem compiler_family_resources (p : Nat → Compiler.Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock (compilerCircuit (p N))) ∧
    PolynomiallyBounded (fun N =>
      (ConcreteFramedVerifierTM2.controlBits (compilerCircuit (p N))).length) := by
  obtain ⟨hi, ho⟩ := compiler_widths_polynomiallyBounded p hn
  have hg := compiler_gates_polynomiallyBounded p hn
  exact ⟨totalClock_polynomiallyBounded _ hi hg ho, controlBits_polynomiallyBounded _ hi hg ho⟩

/-- One pair of polynomial envelopes bounds the real original-tape runs for all
parameters, with the literal original unranking function as output. -/
theorem compiler_family_implementation (p : Nat → Compiler.Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (compilerCircuit (p N))).length ≤ control.eval N ∧
      ∀ bits : Fin (Config.ofCompiler (p N)).rankWidth → Bool,
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (compilerCircuit (p N)))
          (List.ofFn bits) (some (List.ofFn (sampler (Config.ofCompiler (p N)) bits)))
          (clock.eval N)) := by
  obtain ⟨hi, ho⟩ := compiler_widths_polynomiallyBounded p hn
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => compilerCircuit (p N)) hi (compiler_gates_polynomiallyBounded p hn) ho
  refine ⟨clock, control, fun N => ⟨(h N).1, fun bits => ?_⟩⟩
  simpa only [compilerCircuit_eval] using (h N).2 bits

/-- For parameters generated from the common evaluator graph, even the
sampler dimension envelope follows from the sole graph-wire premise. -/
theorem generated_family_implementation
    (s a m : Nat → Nat) (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hgraph : PolynomiallyBounded m) :
    ∃ clock control : Monomial, ∀ N,
      let p := CompiledPublicData.parameters (g N) N
      (ConcreteFramedVerifierTM2.controlBits (compilerCircuit p)).length ≤ control.eval N ∧
      ∀ bits : Fin (Config.ofCompiler p).rankWidth → Bool,
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (compilerCircuit p)) (List.ofFn bits)
          (some (List.ofFn (sampler (Config.ofCompiler p) bits))) (clock.eval N)) :=
  compiler_family_implementation _ (generated_n_polynomiallyBounded s a m g hgraph)

end NuSeal.FixedWeightTM2
