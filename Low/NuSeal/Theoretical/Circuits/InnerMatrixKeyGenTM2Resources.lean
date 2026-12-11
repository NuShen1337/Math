import Theoretical.Circuits.InnerMatrixKeyGenTM2

/-!
# Polynomial machine families for exact original key generation

Only original Config dimensions have polynomial-envelope premises. The rank
width, fixed-weight graph, matrix sampler and modular A·x are derived, as are
all literal, complete-control and real transition-clock costs. Uniform prime,
binomial-table and graph construction are explicitly distinct obligations.
-/
namespace NuSeal.InnerMatrixKeyGenCircuit
open NandArithmetic CompilerCompCircuit InnerMatrixScheme WrapperResources
open NandMachineFamilyResources

attribute [local irreducible] Config.bq Config.m Config.residueWidth Config.rankWidth
  inputLength outputLength aGateBound publicWordGateBound gateBound affineGateBound
  FixedWeightCircuit.gateBudget circuit

set_option maxHeartbeats 4000000

theorem affine_bound {w : Nat → Nat} (hw : PolynomiallyBounded w) :
    PolynomiallyBounded (fun N => affineGateBound (w N)) := by
  have hw1 := polynomiallyBounded_add hw (polynomiallyBounded_const 1)
  have hw2 := polynomiallyBounded_add hw1 hw1
  have hw3 := polynomiallyBounded_add hw2 (polynomiallyBounded_const 1)
  have hs := polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_const 48) hw1) (polynomiallyBounded_const 2)
  unfold affineGateBound
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 21) hw1) hw3)
        (polynomiallyBounded_mul (polynomiallyBounded_const 19) hw2))
      (polynomiallyBounded_const 1)) (polynomiallyBounded_mul hw3 hs)

/-- No machine-realization, fixed-weight-bias or row-arithmetic assumption. -/
theorem size_gate_bounds (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k)) :
    PolynomiallyBounded (fun N => inputLength (c N)) ∧
    PolynomiallyBounded (fun N => outputLength (c N)) ∧
    PolynomiallyBounded (fun N => gateBound (c N)) := by
  have hw : PolynomiallyBounded (fun N => (c N).bq) := by
    unfold Config.bq
    exact polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb) (polynomiallyBounded_const 5)
  have hm : PolynomiallyBounded (fun N => (c N).m) := by
    unfold Config.m
    exact polynomiallyBounded_mul hn (polynomiallyBounded_add hw (polynomiallyBounded_const 4))
  have hr : PolynomiallyBounded (fun N => (c N).residueWidth) := by
    unfold Config.residueWidth
    exact polynomiallyBounded_add hw (polynomiallyBounded_mul (polynomiallyBounded_const 2) hn)
  have hrank : PolynomiallyBounded (fun N => (c N).rankWidth) :=
    polynomiallyBounded_of_le
      (polynomiallyBounded_add (polynomiallyBounded_add hm (polynomiallyBounded_const 1))
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hn))
      (fun N => FixedWeightCircuit.rankWidth_le (c N))
  have hi : PolynomiallyBounded (fun N => inputLength (c N)) := by
    simp only [inputLength_eq]
    repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  have ho : PolynomiallyBounded (fun N => outputLength (c N)) := by
    simp only [outputLength_eq]
    repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  have hm1 := polynomiallyBounded_add hm (polynomiallyBounded_const 1)
  have hm2 := polynomiallyBounded_add hm (polynomiallyBounded_const 2)
  have hf : PolynomiallyBounded (fun N => FixedWeightCircuit.gateBudget (c N).rankWidth (c N).m) := by
    unfold FixedWeightCircuit.gateBudget
    exact polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_const 8)
        (polynomiallyBounded_mul hrank
          (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 48) hm2)
            (polynomiallyBounded_const 2))))
      (polynomiallyBounded_mul hm
        (polynomiallyBounded_add
          (polynomiallyBounded_add
            (polynomiallyBounded_mul (polynomiallyBounded_const 192) (polynomiallyBounded_pow hm1 2))
            (polynomiallyBounded_mul (polynomiallyBounded_const 256) hm1))
          (polynomiallyBounded_const 26)))
  have ha : PolynomiallyBounded (fun N => aGateBound (c N)) := by
    unfold aGateBound
    exact polynomiallyBounded_add (polynomiallyBounded_const 1)
      (polynomiallyBounded_mul hr
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_const 48)
            (polynomiallyBounded_add hw (polynomiallyBounded_const 1)))
          (polynomiallyBounded_const 2)))
  have hp : PolynomiallyBounded (fun N => publicWordGateBound (c N)) := by
    unfold publicWordGateBound
    exact polynomiallyBounded_add ha
      (polynomiallyBounded_mul hm (polynomiallyBounded_add (affine_bound hw) ha))
  refine ⟨hi,ho,?_⟩
  unfold gateBound
  exact polynomiallyBounded_add (polynomiallyBounded_add hf (polynomiallyBounded_const 3))
    (polynomiallyBounded_mul ho hp)

theorem machine_resources_polynomiallyBounded (c : Nat → Config) (hpos : ∀ N, 0 < (c N).n)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k)) :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock (circuit (c N) (hpos N))) ∧
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits (circuit (c N) (hpos N))).length) := by
  obtain ⟨hi,ho,hg⟩ := size_gate_bounds c hn hb hk
  have hg' : PolynomiallyBounded (fun N => (circuit (c N) (hpos N)).gates) :=
    polynomiallyBounded_of_le hg (fun N => circuit_gates_le (c N) (hpos N))
  exact ⟨totalClock_polynomiallyBounded _ hi hg' ho, controlBits_polynomiallyBounded _ hi hg' ho⟩

/-- Every G,t and every complete original tape is covered by the same finite control. -/
theorem family_implementation (c : Nat → Config) (hc : ∀ N, (c N).Fits) (hpos : ∀ N, 0 < (c N).n)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k)) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (circuit (c N) (hpos N))).length ≤ control.eval N ∧
      ∀ (G : Matrix (Fin (c N).n) (Fin (c N).k) (ZMod (c N).q))
        (t : Fin (c N).n → ZMod (c N).q) (tape : KeyTape (c N)),
        Nonempty (Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (circuit (c N) (hpos N)))
          (List.ofFn (rawInput (c N) G t tape))
          (some (List.ofFn (outputBits (c N) (keyGen (c N) G t tape)))) (clock.eval N)) := by
  obtain ⟨clock, ht⟩ := (machine_resources_polynomiallyBounded c hpos hn hb hk).1
  obtain ⟨control, hctl⟩ := (machine_resources_polynomiallyBounded c hpos hn hb hk).2
  refine ⟨clock,control,fun N => ⟨hctl N,fun G t tape => ?_⟩⟩
  exact ⟨{
    steps := NandTM2Framing.totalClock (circuit (c N) (hpos N))
    evals_in_steps := by
      simpa only [NandTM2Framing.outputsInExactTime, circuit_original _ (hc N)] using
        (NandTM2Framing.outputsInExactTime (circuit (c N) (hpos N))
          (rawInput (c N) G t tape)).evals_in_steps
    steps_le_m := ht N
  }⟩

theorem compiler_family_implementation (p : Nat → Compiler.Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (circuit (Config.ofCompiler (p N)) (Compiler.parameter_n_pos (p N)))).length ≤ control.eval N ∧
      ∀ (G : Matrix (Fin (Config.ofCompiler (p N)).n) (Fin (Config.ofCompiler (p N)).k)
          (ZMod (Config.ofCompiler (p N)).q))
        (t : Fin (Config.ofCompiler (p N)).n → ZMod (Config.ofCompiler (p N)).q)
        (tape : KeyTape (Config.ofCompiler (p N))),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (circuit (Config.ofCompiler (p N)) (Compiler.parameter_n_pos (p N))))
          (List.ofFn (rawInput (Config.ofCompiler (p N)) G t tape))
          (some (List.ofFn (outputBits (Config.ofCompiler (p N))
            (keyGen (Config.ofCompiler (p N)) G t tape)))) (clock.eval N)) :=
  family_implementation (fun N => Config.ofCompiler (p N))
    (fun N => ofCompiler_fits (p N)) (fun N => Compiler.parameter_n_pos (p N)) hn
    (polynomiallyBounded_of_le hn (fun N => parameter_b_le_n (p N)))
    (parameter_coefficients_polynomiallyBounded p hn)

theorem generated_family_implementation (s a m : Nat → Nat)
    (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N)) (hg : PolynomiallyBounded m) :
    let p := fun N => (g N).pinned (fun _ => false) |>.compilerParameters N
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (circuit (Config.ofCompiler (p N)) (Compiler.parameter_n_pos (p N)))).length ≤ control.eval N ∧
      ∀ (G : Matrix (Fin (Config.ofCompiler (p N)).n) (Fin (Config.ofCompiler (p N)).k)
          (ZMod (Config.ofCompiler (p N)).q))
        (t : Fin (Config.ofCompiler (p N)).n → ZMod (Config.ofCompiler (p N)).q)
        (tape : KeyTape (Config.ofCompiler (p N))),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (circuit (Config.ofCompiler (p N)) (Compiler.parameter_n_pos (p N))))
          (List.ofFn (rawInput (Config.ofCompiler (p N)) G t tape))
          (some (List.ofFn (outputBits (Config.ofCompiler (p N))
            (keyGen (Config.ofCompiler (p N)) G t tape)))) (clock.eval N)) :=
  compiler_family_implementation _ (generated_n_polynomiallyBounded s a m g hg)

end NuSeal.InnerMatrixKeyGenCircuit
