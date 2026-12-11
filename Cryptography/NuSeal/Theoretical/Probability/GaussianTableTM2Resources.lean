import Theoretical.Probability.GaussianTableTM2
import Theoretical.Probability.GaussianTableBitResources

/-!
# Uniform-in-size bounds for the actual Gaussian table machines

Only the actual dimension n needs a polynomial envelope. The original table
precision, rank bitlength, number of entries, raw tape, exact NAND graph,
serialized literals, whole finite control and measured execution clock then
have polynomial bounds. The fixed table is compiled data. This does not
certify uniform rational Taylor-table construction.
-/
namespace NuSeal.GaussianTableTM2
open NandArithmetic InnerMatrixScheme WrapperResources NandMachineFamilyResources

attribute [local irreducible] circuit

/-- Full control includes the start label and all finite callback truth tables. -/
theorem circuit_controlSize_le (c : Config) :
    (ConcreteFramedVerifierTM2.controlBits (circuit c)).length ≤
      434 * (literalBudget c + 30)^2 :=
  (ConcreteFramedVerifierTM2.controlBits_bound (circuit c)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (circuit_literalSize_le c) 30) 2))

/-- The uniform interpreter pays the same complete serialized input length. -/
theorem circuit_encodedLength_le (c : Config) (tape : NoiseTape c) :
    (NandTM2.encodeInput (circuit c) tape).length ≤ c.noiseWidth + literalBudget c := by
  rw [NandTM2.encodeInput_length]
  exact Nat.add_le_add_left (circuit_literalSize_le c) _

theorem tableEntries_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n)) :
    PolynomiallyBounded (fun N => (c N).tableEntries) := by
  unfold Config.tableEntries
  exact polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_pow hn 2))
    (polynomiallyBounded_const 1)

theorem rankWidth_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n)) :
    PolynomiallyBounded (fun N => rankWidth (c N)) := by
  apply polynomiallyBounded_of_le (GaussianTableBitResources.noiseWidth_polynomiallyBounded c hn)
  intro N
  unfold rankWidth Config.noiseWidth
  omega

theorem gateBudget_le (c : Config) :
    gateBudget c ≤ 4 + c.noiseWidth * (48 * (rankWidth c + 1) + 2) + 3 +
      c.tableEntries * (1 + 20 * rankWidth c) + 19 * c.tableEntries^2 := by
  have h : c.tableEntries * (c.tableEntries - 1) / 2 ≤ c.tableEntries^2 :=
    (Nat.div_le_self _ _).trans (by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  unfold gateBudget ModuloSamplerTM2.gateBudget
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 19 h) _

theorem circuit_gates_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n)) :
    PolynomiallyBounded (fun N => (circuit (c N)).gates) := by
  have hi := GaussianTableBitResources.noiseWidth_polynomiallyBounded c hn
  have hw := rankWidth_polynomiallyBounded c hn
  have ho := tableEntries_polynomiallyBounded c hn
  simp only [circuit_gates]
  apply polynomiallyBounded_of_le (g := fun N =>
    4 + (c N).noiseWidth * (48 * (rankWidth (c N) + 1) + 2) + 3 +
      (c N).tableEntries * (1 + 20 * rankWidth (c N)) + 19 * (c N).tableEntries^2)
  · exact polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_add (polynomiallyBounded_const 4)
            (polynomiallyBounded_mul hi
              (polynomiallyBounded_add
                (polynomiallyBounded_mul (polynomiallyBounded_const 48)
                  (polynomiallyBounded_add hw (polynomiallyBounded_const 1)))
                (polynomiallyBounded_const 2))))
          (polynomiallyBounded_const 3))
        (polynomiallyBounded_mul ho
          (polynomiallyBounded_add (polynomiallyBounded_const 1)
            (polynomiallyBounded_mul (polynomiallyBounded_const 20) hw))))
      (polynomiallyBounded_mul (polynomiallyBounded_const 19) (polynomiallyBounded_pow ho 2))
  · exact fun N => gateBudget_le (c N)

/-- The clock and full finite control are derived from actual n, without
caller-supplied gate, table-value, or running-time assumptions. -/
theorem machine_resources_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n)) :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock (circuit (c N))) ∧
    PolynomiallyBounded (fun N =>
      (ConcreteFramedVerifierTM2.controlBits (circuit (c N))).length) := by
  have hi := GaussianTableBitResources.noiseWidth_polynomiallyBounded c hn
  have hg := circuit_gates_polynomiallyBounded c hn
  have ho := tableEntries_polynomiallyBounded c hn
  exact ⟨totalClock_polynomiallyBounded _ hi hg ho, controlBits_polynomiallyBounded _ hi hg ho⟩

/-- One pair of polynomial envelopes covers every exact original sampler run
and every complete control description in the public-parameter family. -/
theorem family_implementation (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n)) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (circuit (c N))).length ≤ control.eval N ∧
      ∀ tape : NoiseTape (c N),
        Nonempty (Turing.TM2OutputsInTime (machine (c N)) (List.ofFn tape)
          (some ((noiseIndexEncoding (c N)).encode (sampleNoiseIndex (c N) tape)))
          (clock.eval N)) := by
  obtain ⟨clock, ht⟩ := (machine_resources_polynomiallyBounded c hn).1
  obtain ⟨control, hc⟩ := (machine_resources_polynomiallyBounded c hn).2
  refine ⟨clock, control, fun N => ⟨hc N, fun tape => ?_⟩⟩
  exact ⟨{ steps := NandTM2Framing.totalClock (circuit (c N))
           evals_in_steps := raw_run (c N) tape
           steps_le_m := ht N }⟩

/-- Original compiler family: its actual n alone determines the resource bound. -/
theorem compiler_family_implementation (p : Nat → Compiler.Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (circuit (Config.ofCompiler (p N)))).length ≤
        control.eval N ∧
      ∀ tape : NoiseTape (Config.ofCompiler (p N)),
        Nonempty (Turing.TM2OutputsInTime (machine (Config.ofCompiler (p N))) (List.ofFn tape)
          (some ((noiseIndexEncoding (Config.ofCompiler (p N))).encode
            (sampleNoiseIndex (Config.ofCompiler (p N)) tape))) (clock.eval N)) :=
  family_implementation (fun N => Config.ofCompiler (p N)) hn

end NuSeal.GaussianTableTM2
