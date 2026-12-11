import Theoretical.Circuits.ConstructedPublicTestMachine
import Theoretical.Compiler.CompilerCompTM2GlobalResources
import Theoretical.Source.CountVerifierTM2Generated

/-! # One fixed polynomial family for Comp + count + actual public verification -/
namespace NuSeal.ConstructedPublicTestCircuit
open Compiler CompilerCompAssembly CompilerCompCircuit NandArithmetic WrapperResources
open NandMachineFamilyResources

/-- The original generated Comp graph envelope is itself polynomial, with no
prime/width/clock assumption supplied by the caller. -/
theorem compGraphScale_polynomiallyBounded (s a m : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N)) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => commonGraphScale (g N) N) := by
  have hs : PolynomiallyBounded s :=
    polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  have hg : PolynomiallyBounded (fun N => (g N).program.gates) :=
    polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).2)
  have hi : PolynomiallyBounded (fun N : Nat => N) := ⟨⟨1,1⟩, by intro N; simp [Monomial.eval]⟩
  unfold commonGraphScale graphScale
  exact (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add (polynomiallyBounded_add hi (polynomiallyBounded_mul (polynomiallyBounded_pow (polynomiallyBounded_const 2) 20) (polynomiallyBounded_pow (polynomiallyBounded_add (polynomiallyBounded_add hm (polynomiallyBounded_mul (polynomiallyBounded_const 3) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 3) hg) hs) (polynomiallyBounded_const 3)))) (polynomiallyBounded_const 1)) 2))) (polynomiallyBounded_const 1)))

theorem compGateEnvelope_polynomiallyBounded {f : Nat → Nat}
    (hf : PolynomiallyBounded f) : PolynomiallyBounded (fun N => gateEnvelope (f N)) := by
  unfold gateEnvelope cellsEnvelope stateBitsEnvelope scalarBitsEnvelope
    columnEnvelope wordEnvelope modulusEnvelope tagEnvelope
    constructionGateBound initialGateBound affineGateBound signedForwardGateBound
    forwardGateBound CompilerTagCircuit.gateBound expansionGateBound expansionWidth
  exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 6) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 3) (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_mul hf (polynomiallyBounded_mul (polynomiallyBounded_add (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))) (polynomiallyBounded_const 1)) (polynomiallyBounded_const 256))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 2) (polynomiallyBounded_mul (polynomiallyBounded_const 8) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)))) (polynomiallyBounded_mul (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 48) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 2)))))) (polynomiallyBounded_mul hf (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_mul hf (polynomiallyBounded_mul (polynomiallyBounded_add (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))) (polynomiallyBounded_const 1)) (polynomiallyBounded_const 256))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 21) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 1))) (polynomiallyBounded_mul (polynomiallyBounded_const 19) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))))) (polynomiallyBounded_const 1)) (polynomiallyBounded_mul (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 48) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 2)))))))) (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_mul hf (polynomiallyBounded_mul (polynomiallyBounded_add (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))) (polynomiallyBounded_const 1)) (polynomiallyBounded_const 256))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_mul (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 3) (polynomiallyBounded_mul (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 20) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))) (polynomiallyBounded_const 1)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf))) (polynomiallyBounded_const 1)))) (polynomiallyBounded_mul (polynomiallyBounded_const 19) (polynomiallyBounded_pow (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))) 2)))) (polynomiallyBounded_mul (polynomiallyBounded_const 40) (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))))) (polynomiallyBounded_const 7))) (polynomiallyBounded_const 1)))) (polynomiallyBounded_const 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 28) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)))) (polynomiallyBounded_mul (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 48) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 2)))))) (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_mul hf (polynomiallyBounded_const 256)) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_mul hf (polynomiallyBounded_add hf (polynomiallyBounded_const 90))) (polynomiallyBounded_const 256)) (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 256) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 1) (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 21) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 1)))) (polynomiallyBounded_const 1)) (polynomiallyBounded_mul (polynomiallyBounded_const 19) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 256))))) (polynomiallyBounded_const 2)) (polynomiallyBounded_mul (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 256)) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 48) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 32) (polynomiallyBounded_pow hf 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 2))))))

theorem statement_gates_polynomiallyBounded (s a m payload : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N)) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => (statementCircuit (g N) N (payload N)).gates) :=
  polynomiallyBounded_of_le
    (compGateEnvelope_polynomiallyBounded (compGraphScale_polynomiallyBounded s a m g hm))
    (fun N => statementCircuit_gates_le_graph (g N) N (payload N))

theorem compInput_polynomiallyBounded (s a m : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N)) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => commonInputLength (g N) N) := by
  exact polynomiallyBounded_add
    (polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1))
    (generated_publicTape_polynomiallyBounded s a m g hm)

/-- Public ordinary-input size: the Comp input plus every complete-table bit. -/
theorem input_polynomiallyBounded (s a m n : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun N => inputLength (g N) N (n N)) := by
  exact polynomiallyBounded_add (compInput_polynomiallyBounded s a m g hm)
    (polynomiallyBounded_mul
      (polynomiallyBounded_add (generated_witness_polynomiallyBounded s a m g hm)
        (polynomiallyBounded_const 2)) hn)

/-- All deterministic gates are charged in one actual input-consuming graph. -/
theorem circuit_gates_polynomiallyBounded (s a m payload n : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)
    (hn : PolynomiallyBounded n) (hpos : ∀ N, 0 < n N) :
    PolynomiallyBounded (fun N => (circuit (g N) N (payload N) (n N) (hpos N)).gates) := by
  have hd := generated_n_polynomiallyBounded s a m g hm
  have hc := parameter_coefficients_polynomiallyBounded _ hd
  have hf := parameter_fieldWidth_polynomiallyBounded _ hd
  have hb := parameter_magnitudeWidth_polynomiallyBounded _ hd
  have hk := generated_kappa_polynomiallyBounded s a m payload g hm hp
  simp only [circuit_gates]
  exact polynomiallyBounded_add (statement_gates_polynomiallyBounded s a m payload g hm)
    (CountVerifierTM2Resources.circuit_gates_polynomiallyBounded hd hc hf hb hk hn hpos)

/-- No formatted xi, gate budget, machine clock or control bound is a premise. -/
theorem family_implementation (s a m payload n : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)
    (hn : PolynomiallyBounded n) (hpos : ∀ N, 0 < n N) :
    ∃ clock control : Monomial, ∀ N,
      let c := circuit (g N) N (payload N) (n N) (hpos N)
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ control.eval N ∧
      ∀ (code : Fin (s N) → Bool) (tape : CompiledPublicData.Tape (g N) N)
        (samples : Table (g N) N (n N)),
        Nonempty (Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine c)
          (List.ofFn (rawInputs (g N) N (n N) code tape samples))
          (some [CompiledPublicData.verify (g N) N code tape (countExtractor samples)])
          (clock.eval N)) := by
  let cs := fun N => circuit (g N) N (payload N) (n N) (hpos N)
  have ht := totalClock_polynomiallyBounded cs (input_polynomiallyBounded s a m n g hm hn)
    (circuit_gates_polynomiallyBounded s a m payload n g hm hp hn hpos)
    (polynomiallyBounded_const 1)
  have hc := controlBits_polynomiallyBounded cs (input_polynomiallyBounded s a m n g hm hn)
    (circuit_gates_polynomiallyBounded s a m payload n g hm hp hn hpos)
    (polynomiallyBounded_const 1)
  obtain ⟨clock,ht⟩ := ht
  obtain ⟨control,hc⟩ := hc
  refine ⟨clock,control,fun N => ⟨hc N, fun code tape samples => ?_⟩⟩
  exact ⟨{
    steps := NandTM2Framing.totalClock (cs N)
    evals_in_steps := raw_run (g N) N (payload N) (n N) (hpos N) code tape samples
    steps_le_m := ht N
  }⟩

/-- The original inverse-polynomial threshold supplies both positivity and the
sample envelope, leaving only graph/payload resource hypotheses. -/
theorem original_family_implementation (s a m payload : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)
    (Ca da : Nat) (hCa : 0 < Ca) :
    ∃ clock control : Monomial, ∀ N,
      let n := CountVerifierTM2Generated.samples s a m payload g Ca da N
      let hn := CountVerifierTM2Generated.samples_pos s a m payload g Ca da hCa N
      let c := circuit (g N) N (payload N) n hn
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ control.eval N ∧
      ∀ (code : Fin (s N) → Bool) (tape : CompiledPublicData.Tape (g N) N)
        (samples : Table (g N) N n),
        Nonempty (Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine c)
          (List.ofFn (rawInputs (g N) N n code tape samples))
          (some [CompiledPublicData.verify (g N) N code tape (countExtractor samples)])
          (clock.eval N)) :=
  family_implementation s a m payload _ g hm hp
    (CountVerifierTM2Generated.generated_samples_polynomiallyBounded s a m payload g Ca da hCa hm hp)
    (CountVerifierTM2Generated.samples_pos s a m payload g Ca da hCa)

end NuSeal.ConstructedPublicTestCircuit
