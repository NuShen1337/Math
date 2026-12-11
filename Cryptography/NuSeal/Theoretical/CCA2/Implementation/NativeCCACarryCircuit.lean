import Theoretical.CCA2.Sampling.NativeCCASamplingTwoStage

set_option backward.isDefEq.respectTransparency false

/-! Actual NAND compilation retaining the complete private simulator state
between stages. Source output selection is unchanged. State is an additional
trusted output suffix of this enclosing compiler, never a source wire input.
-/
namespace NuSeal.NativeCCA.CarryCircuit
open EncodedOracleDAG ClassicalOracleBackend FiniteRealLaw

variable {sig : Signature} {stateWidth : Nat → Nat}

def circuit {n m : Nat} (impl : StatefulBackend.Implementation sig stateWidth)
    (source : EncodedOracleDAG.Circuit sig n m) :
    NandArithmetic.Circuit ((n+stateWidth 0)+(1+StatefulBackend.coins impl source.program))
      (m+stateWidth source.program.calls) :=
  (StatefulBackend.lower impl source.program
    (fun i => (i.castAdd (stateWidth 0)).castAdd (1+StatefulBackend.coins impl source.program))
    (fun i => (i.natAdd n).castAdd (1+StatefulBackend.coins impl source.program))
    ((0 : Fin (1+StatefulBackend.coins impl source.program)).natAdd (n+stateWidth 0))
    (fun i => (i.natAdd 1).natAdd (n+stateWidth 0))).mapOutput
      (Fin.addCases (fun i => (source.output i).castAdd (stateWidth source.program.calls))
        (fun i => i.natAdd source.wires))

def primitive {n m : Nat} (impl : StatefulBackend.Implementation sig stateWidth)
    (source : EncodedOracleDAG.Circuit sig n m) : Primitive (n+stateWidth 0) (m+stateWidth source.program.calls) :=
  ⟨1+StatefulBackend.coins impl source.program,circuit impl source⟩

theorem eval_circuit {n m : Nat} (impl : StatefulBackend.Implementation sig stateWidth)
    (source : EncodedOracleDAG.Circuit sig n m) (input : Bits n) (initial : Bits (stateWidth 0))
    (seed : Bool) (tape : Bits (StatefulBackend.coins impl source.program)) :
    (circuit impl source).eval (rawInput (Fin.append input initial) seed tape) =
      Fin.append ((StatefulBackend.run impl source.program input initial tape).1 ∘ source.output)
        (StatefulBackend.run impl source.program input initial tape).2 := by
  rw [circuit,NandArithmetic.Circuit.eval_mapOutput,StatefulBackend.eval_lower]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [rawInput,Function.comp_def]

theorem gates_circuit {n m : Nat} (impl : StatefulBackend.Implementation sig stateWidth)
    (source : EncodedOracleDAG.Circuit sig n m) :
    (circuit impl source).gates = StatefulBackend.gateCount impl source.program := by
  simp only [circuit,NandArithmetic.Circuit.gates_mapOutput,StatefulBackend.gates_lower]

theorem primitive_run {n m : Nat} (impl : StatefulBackend.Implementation sig stateWidth)
    (source : EncodedOracleDAG.Circuit sig n m) (input : Bits n) (initial : Bits (stateWidth 0))
    (seed : Bits 1) (tape : Bits (StatefulBackend.coins impl source.program)) :
    (primitive impl source).run (Fin.append input initial) (Fin.append seed tape) =
      Fin.append ((StatefulBackend.run impl source.program input initial tape).1 ∘ source.output)
        (StatefulBackend.run impl source.program input initial tape).2 := by
  have hs : seed = fun _ : Fin 1 => seed 0 := by funext i; congr 1; exact Fin.eq_zero i
  rw [hs]
  exact eval_circuit impl source input initial (seed 0) tape

/-- Complete law, including retained state and the ignored extra synthesis
bit. No finite kernel efficiency or correct simulation field is postulated.
-/
theorem primitive_law {n m : Nat} (impl : StatefulBackend.Implementation sig stateWidth)
    (source : EncodedOracleDAG.Circuit sig n m) (input : Bits n) (initial : Bits (stateWidth 0)) :
    (primitive impl source).law (Fin.append input initial) =
      (StatefulBackend.eval impl source.program input initial).map (fun out => Fin.append (out.1 ∘ source.output) out.2) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map]
  change (uniform (Bits (1+StatefulBackend.coins impl source.program))).expect
    (fun tape => test ((primitive impl source).run (Fin.append input initial) tape)) = _
  rw [expect_uniform_append]
  have h := congrArg (fun law => law.expect (fun out => test (Fin.append (out.1 ∘ source.output) out.2)))
    (StatefulBackend.run_law impl source.program input initial)
  simp only [expect_map] at h
  simp only [primitive_run,h,expect_const]

theorem polynomial_family {signatures : Nat → Signature} {states : Nat → Nat → Nat}
    {inputs outputs : Nat → Nat} (impl : ∀ N, StatefulBackend.Implementation (signatures N) (states N))
    (source : ∀ N, EncodedOracleDAG.Circuit (signatures N) (inputs N) (outputs N)) (coinBound gateBound : Nat → Nat)
    (hi : WrapperResources.PolynomiallyBounded inputs)
    (hs : WrapperResources.PolynomiallyBounded (fun N => states N 0))
    (ho : WrapperResources.PolynomiallyBounded outputs)
    (hf : WrapperResources.PolynomiallyBounded (fun N => states N (source N).program.calls))
    (hc : WrapperResources.PolynomiallyBounded (fun N => (source N).program.constants))
    (hg : WrapperResources.PolynomiallyBounded (fun N => (source N).program.gates))
    (hq : WrapperResources.PolynomiallyBounded (fun N => (source N).program.calls))
    (hr : WrapperResources.PolynomiallyBounded coinBound) (hb : WrapperResources.PolynomiallyBounded gateBound)
    (hcoins : ∀ N q, q ≤ (source N).program.calls → ∀ op, (impl N q op).coins ≤ coinBound N)
    (hgates : ∀ N q, q ≤ (source N).program.calls → ∀ op, (impl N q op).circuit.gates ≤ gateBound N) :
    PolynomialFamily (fun N => primitive (impl N) (source N)) := by
  open WrapperResources in
  have hraw := polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_of_le (polynomiallyBounded_mul hq hr)
      (fun N => StatefulBackend.coins_le (impl N) (source N).program (coinBound N) (hcoins N)))
  open WrapperResources in
  have hgate := polynomiallyBounded_of_le
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 3) hc) hg)
      (polynomiallyBounded_mul hq hb))
    (fun N => StatefulBackend.gateCount_le (impl N) (source N).program (gateBound N) (hgates N))
  apply polynomialFamily_of_dimensions
  · exact WrapperResources.polynomiallyBounded_add hi hs
  · exact hraw
  · exact WrapperResources.polynomiallyBounded_add ho hf
  · simpa only [primitive,gates_circuit] using hgate

end NuSeal.NativeCCA.CarryCircuit
