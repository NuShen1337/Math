import Theoretical.Circuits.InnerMatrixEncryptionTM2
import Theoretical.Probability.GaussianTableTM2Resources

/-!
# Polynomial families of the actual original raw-encryption machines

Only the numerical Config dimensions need envelopes. For compiler-generated
configs, the original dimension theorem discharges all of them. The finite
Gaussian table, actual graphs, full-control descriptions and execution clocks
are charged. This remains a nonuniform machine family; uniform table/prime
construction and cryptographic QPT admission are not inferred.
-/
namespace NuSeal.InnerMatrixEncryptionCircuit
open NandArithmetic CompilerCompCircuit InnerMatrixScheme WrapperResources
open NandMachineFamilyResources

set_option maxHeartbeats 4000000

attribute [local irreducible] Config.bq Config.m Config.residueWidth Config.noiseWidth
  Config.tableEntries Config.payloadLength rawLength inputLength affineGateBound
  GaussianTableTM2.gateBudget rawEncryptionCircuit samplerFieldGateBound
  samplerGateBound gateBound wordGateBound rawGateBound

/-- Public widths and input/output lengths follow from actual Config n,b,k. -/
theorem size_bounds (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k)) :
    PolynomiallyBounded (fun N => rawLength (c N)) ∧
    PolynomiallyBounded (fun N => inputLength (c N)) ∧
    PolynomiallyBounded (fun N => (c N).payloadLength) := by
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
  have he := GaussianTableBitResources.noiseWidth_polynomiallyBounded c hn
  have hi : PolynomiallyBounded (fun N => inputLength (c N)) := by
    simp only [inputLength, fieldCount_eq]
    repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  refine ⟨?_, hi, ?_⟩
  · simp only [rawLength_eq]
    repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  · unfold Config.payloadLength
    repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul

/-- No runtime, gate or table-size premise is supplied by the caller. -/
theorem rawEncryption_gates_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k)) :
    PolynomiallyBounded (fun N => (rawEncryptionCircuit (c N)).gates) := by
  have hw : PolynomiallyBounded (fun N => (c N).bq) := by
    unfold Config.bq
    exact polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb) (polynomiallyBounded_const 5)
  have hr : PolynomiallyBounded (fun N => (c N).residueWidth) := by
    unfold Config.residueWidth
    exact polynomiallyBounded_add hw (polynomiallyBounded_mul (polynomiallyBounded_const 2) hn)
  have ht := GaussianTableTM2.tableEntries_polynomiallyBounded c hn
  have hg : PolynomiallyBounded (fun N => GaussianTableTM2.gateBudget (c N)) := by
    simpa only [GaussianTableTM2.circuit_gates] using GaussianTableTM2.circuit_gates_polynomiallyBounded c hn
  have hw1 := polynomiallyBounded_add hw (polynomiallyBounded_const 1)
  have hw2 := polynomiallyBounded_add hw1 hw1
  have hw3 := polynomiallyBounded_add hw2 (polynomiallyBounded_const 1)
  have hstep := polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_const 48) hw1) (polynomiallyBounded_const 2)
  have ha : PolynomiallyBounded (fun N => affineGateBound (c N).bq) := by
    unfold affineGateBound
    exact polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_mul
            (polynomiallyBounded_mul (polynomiallyBounded_const 21) hw1) hw3)
          (polynomiallyBounded_mul (polynomiallyBounded_const 19) hw2))
        (polynomiallyBounded_const 1))
      (polynomiallyBounded_mul hw3 hstep)
  obtain ⟨_, hi, ho⟩ := size_bounds c hn hb hk
  have hf : PolynomiallyBounded (fun N => samplerFieldGateBound (c N)) := by
    unfold samplerFieldGateBound
    exact polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_add (polynomiallyBounded_add hg (polynomiallyBounded_const 3))
            (polynomiallyBounded_mul ht hstep)) ha) (polynomiallyBounded_const 1))
      (polynomiallyBounded_mul hr hstep)
  have hs : PolynomiallyBounded (fun N => samplerGateBound (c N)) := by
    unfold samplerGateBound
    exact polynomiallyBounded_add (polynomiallyBounded_const 3) (polynomiallyBounded_mul hi hf)
  have hwg : PolynomiallyBounded (fun N => wordGateBound (c N)) := by
    unfold wordGateBound
    exact polynomiallyBounded_mul
      (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hn)
        (polynomiallyBounded_const 3)) (polynomiallyBounded_add ha (polynomiallyBounded_const 2))
  have hgate : PolynomiallyBounded (fun N => gateBound (c N)) := by
    unfold gateBound
    exact polynomiallyBounded_add (polynomiallyBounded_const 3) (polynomiallyBounded_mul ho hwg)
  exact polynomiallyBounded_of_le (polynomiallyBounded_add hs hgate)
    (fun N => by simpa only [rawGateBound] using rawEncryptionCircuit_gates_le (c N))

theorem rawEncryption_resources_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k)) :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock (rawEncryptionCircuit (c N))) ∧
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits (rawEncryptionCircuit (c N))).length) := by
  obtain ⟨hi, _, ho⟩ := size_bounds c hn hb hk
  have hg := rawEncryption_gates_polynomiallyBounded c hn hb hk
  exact ⟨totalClock_polynomiallyBounded _ hi hg ho, controlBits_polynomiallyBounded _ hi hg ho⟩

/-- One polynomial clock/control pair covers every key, message and original tape. -/
theorem rawEncryption_family_implementation (c : Nat → Config) (hc : ∀ N, (c N).Fits)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k)) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (rawEncryptionCircuit (c N))).length ≤ control.eval N ∧
      ∀ (pk : PublicKey (c N)) (b : Bool) (tape : EncryptionTape (c N)),
        Nonempty (Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (rawEncryptionCircuit (c N)))
          (List.ofFn (rawInput (c N) pk b tape))
          (some (List.ofFn (encryptPayload (c N) pk b tape))) (clock.eval N)) := by
  obtain ⟨clock, ht⟩ := (rawEncryption_resources_polynomiallyBounded c hn hb hk).1
  obtain ⟨control, hcontrol⟩ := (rawEncryption_resources_polynomiallyBounded c hn hb hk).2
  refine ⟨clock, control, fun N => ⟨hcontrol N, fun pk b tape => ?_⟩⟩
  exact ⟨{
    steps := NandTM2Framing.totalClock (rawEncryptionCircuit (c N))
    evals_in_steps := by
      simpa only [NandTM2Framing.outputsInExactTime, rawEncryptionCircuit_original _ (hc N)] using
        (NandTM2Framing.outputsInExactTime (rawEncryptionCircuit (c N))
          (rawInput (c N) pk b tape)).evals_in_steps
    steps_le_m := ht N
  }⟩

/-- Original compiler configs require only the actual compiler dimension envelope. -/
theorem compilerRawEncryption_family_implementation (p : Nat → Compiler.Parameters)
    (hn : PolynomiallyBounded (fun N => (p N).n)) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (rawEncryptionCircuit (Config.ofCompiler (p N)))).length ≤
        control.eval N ∧
      ∀ (pk : PublicKey (Config.ofCompiler (p N))) (b : Bool) (tape : EncryptionTape (Config.ofCompiler (p N))),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (rawEncryptionCircuit (Config.ofCompiler (p N))))
          (List.ofFn (rawInput (Config.ofCompiler (p N)) pk b tape))
          (some (List.ofFn (encryptPayload (Config.ofCompiler (p N)) pk b tape))) (clock.eval N)) := by
  exact rawEncryption_family_implementation (fun N => Config.ofCompiler (p N))
    (fun N => ofCompiler_fits (p N)) hn
    (polynomiallyBounded_of_le hn (fun N => parameter_b_le_n (p N)))
    (parameter_coefficients_polynomiallyBounded p hn)

/-- A single generated machine per graph/size, never a machine per sampled key. -/
theorem generatedRawEncryption_family_implementation (s a m : Nat → Nat)
    (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hg : PolynomiallyBounded m) :
    let c := fun N => Config.ofCompiler ((g N).pinned (fun _ => false) |>.compilerParameters N)
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (rawEncryptionCircuit (c N))).length ≤ control.eval N ∧
      ∀ (pk : PublicKey (c N)) (b : Bool) (tape : EncryptionTape (c N)),
        Nonempty (Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (rawEncryptionCircuit (c N)))
          (List.ofFn (rawInput (c N) pk b tape))
          (some (List.ofFn (encryptPayload (c N) pk b tape))) (clock.eval N)) :=
  compilerRawEncryption_family_implementation _ (generated_n_polynomiallyBounded s a m g hg)

end NuSeal.InnerMatrixEncryptionCircuit
