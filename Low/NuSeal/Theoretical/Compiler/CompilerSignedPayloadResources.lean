import Theoretical.Compiler.CompilerSignedPayloadRawExt
import Theoretical.Circuits.NandMachineFamilyResources

set_option backward.isDefEq.respectTransparency false

/-!
# Actual original signed extraction: ordinary-input machine resources

The ordinary input consists of the original public tape and the complete source
coefficient encoding. Every parameter is charged to that input: original input
wires inject into generated columns, every column contributes a sign bit, every
tag bit occurs on the public tape, and each coefficient magnitude occurs in
the payload. Consequently all fixed-public-parameter machines use the same
univariate resource polynomials, independent of the graph and public parameters.

The output is literally the original `RawScalarExt` on every decoded raw input.
The machine writes its circuit before running it. Literal addresses, every
finite callback table, the start label, and all transitions are charged here.
These are compiled, nonuniform machine certificates. Uniform code generation,
whole-wrapper composition, and cryptographic class membership remain separate.
-/
namespace NuSeal.CompilerSignedPayload
open Compiler NandArithmetic SourceEncoding Turing Computability

/-- Original input columns are distinct even after the full generated padding. -/
theorem generatedInputColumn_injective {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Function.Injective (generatedInputColumn p N) := by
  have hi : Function.Injective p.program.inputWire := by
    intro i j h
    have he := congrArg (fun k => p.program.eval (fun l => decide (l = i)) k) h
    simp only [NandProgram.eval_inputWire, decide_true] at he
    exact (of_decide_eq_true he.symm).symm
  intro i j h
  apply hi
  simpa only [generatedInputColumn, Sum.inl.injEq] using h

/-- Output length is charged to actual generated columns, without an assumption. -/
theorem inputs_le_generatedWidth {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    n ≤ (p.compilerParameters N).width := by
  have h := Fintype.card_le_of_injective _ (generatedInputColumn_injective p N)
  simpa only [Fintype.card_fin, p.generated_column_card N] using h

/-- Generated columns are charged to the public prefix of the ordinary input. -/
theorem columns_le_inputLength {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (p.compilerParameters N).width ≤ inputLength p N := by
  have h : (p.compilerParameters N).width ≤ p.rawTapeLength N :=
    CompilerTagCircuit.columns_le_publicTapeLength _ _ _ _ _ _
  exact h.trans (Nat.le_add_right _ _)

/-- Every original tag bit is present, including repeated or colliding tags. -/
theorem tagBits_le_inputLength {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (p.compilerParameters N).width * p.tagWidth N ≤ inputLength p N := by
  have h : (p.compilerParameters N).width * p.tagWidth N ≤ p.rawTapeLength N :=
    CompilerTagCircuit.tagBits_le_publicTapeLength _ _ _ _ _ _
  exact h.trans (Nat.le_add_right _ _)

/-- The generated layout is nonempty, so it charges the whole magnitude width. -/
theorem magnitudeWidth_le_inputLength {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    magnitudeWidth (p.compilerParameters N).radius ≤ inputLength p N := by
  have hc : 0 < (p.compilerParameters N).width :=
    lt_of_le_of_lt (Nat.zero_le _) (parameter_width_gt_twice_k (p.compilerParameters N))
  have hmul : 1 ≤ (p.compilerParameters N).width * 256 := by omega
  have h := Nat.mul_le_mul_right (magnitudeWidth (p.compilerParameters N).radius + 1) hmul
  change _ ≤ p.rawTapeLength N +
    ((p.compilerParameters N).width * 256) * (magnitudeWidth (p.compilerParameters N).radius + 1)
  omega

/-- No uncharged output-size parameter occurs in the resource bounds. -/
theorem inputs_le_inputLength {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    n ≤ inputLength p N := (inputs_le_generatedWidth p N).trans (columns_le_inputLength p N)

/-- A common gate polynomial in ordinary input length, independent of all
public parameters, with no hidden tag-width or coefficient-width constant. -/
theorem rawExtGateBound_le_inputPolynomial (L n c t w : Nat)
    (hn : n ≤ L) (hc : c ≤ L) (ht : c * t ≤ L) (hw : w ≤ L) :
    rawExtGateBound n c t w ≤ 500 * (L + 1) ^ 5 := by
  let u := L + 1
  have hu : 1 ≤ u := by omega
  have hcu : c ≤ u := by omega
  have hwu : w ≤ u := by omega
  have hnu : n ≤ u := by omega
  have htu : c * t ≤ u := by omega
  have h2 : u ≤ u ^ 2 := le_self_pow hu (by decide : 2 ≠ 0)
  have h3 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right' hu (by decide : 2 ≤ 3)
  have h4 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right' hu (by decide : 3 ≤ 4)
  have hg : CompilerTagCircuit.gateBound c t ≤ 43 * u ^ 2 := by
    have hc2 := Nat.pow_le_pow_left (by omega : c ≤ u) 2
    unfold CompilerTagCircuit.gateBound
    nlinarith
  have hb : 2 * CompilerTagCircuit.gateBound c t + 40 * c + 7 ≤ 133 * u ^ 2 := by
    nlinarith
  have hp := Nat.mul_le_mul (by omega : c ≤ u) hb
  have hinner : c * (2 * CompilerTagCircuit.gateBound c t + 40 * c + 7) + 4 ≤
      137 * u ^ 3 := by nlinarith [hu.trans (h2.trans h3)]
  have hprod := Nat.mul_le_mul (by omega : w + 2 ≤ 3 * u) hinner
  have hselect : signedSelectGateBound c t w ≤ 424 * u ^ 4 := by
    unfold signedSelectGateBound
    nlinarith
  have hbit : signedSelectGateBound c t w + 40 * w + 20 ≤ 500 * u ^ 4 := by
    nlinarith [hu.trans (h2.trans (h3.trans h4))]
  have htotal := Nat.mul_le_mul (by omega : n ≤ u) hbit
  unfold rawExtGateBound
  calc
    _ ≤ u * (500 * u ^ 4) := htotal
    _ = 500 * (L + 1) ^ 5 := by dsimp [u]; ring

/-- Actual graph size of the complete literal original extractor. -/
theorem rawExtCircuit_gates_le_input {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (rawExtCircuit p N).gates ≤ 500 * (inputLength p N + 1) ^ 5 :=
  (rawExtCircuit_gates_le p N).trans
    (rawExtGateBound_le_inputPolynomial _ _ _ _ _ (inputs_le_inputLength p N)
      (columns_le_inputLength p N) (tagBits_le_inputLength p N) (magnitudeWidth_le_inputLength p N))

/-- Serialized circuit literals include the source header and every unary
address. This auxiliary bound depends only on gate and output envelopes. -/
theorem rawExtLiteral_le_inputPolynomial (L n g : Nat)
    (hn : n ≤ L) (hg : g ≤ 500 * (L + 1) ^ 5) :
    L + g * (2 * (L + g) + 3) + n * (L + g + 2) + 3 ≤
      504000 * (L + 1) ^ 10 := by
  let q := (L + 1) ^ 5
  have hq : 1 ≤ q := by
    have h : 0 < q := by positivity
    omega
  change g ≤ 500 * q at hg
  have hL : L ≤ q := (by omega : L ≤ L + 1).trans
    (le_self_pow (by omega : 1 ≤ L + 1) (by decide : 5 ≠ 0))
  have hq2 : q ≤ q ^ 2 := le_self_pow hq (by decide : 2 ≠ 0)
  have hb : 2 * (L + g) + 3 ≤ 1005 * q := by omega
  have hc : L + g + 2 ≤ 503 * q := by omega
  have hprod := Nat.mul_le_mul hg hb
  have hout := Nat.mul_le_mul (hn.trans hL) hc
  have hsum : L + g * (2 * (L + g) + 3) + n * (L + g + 2) + 3 ≤
      504000 * q ^ 2 := by nlinarith
  simpa only [q, ← pow_mul] using hsum

/-- The complete literal program has a universal degree-ten size bound. -/
theorem rawExtCircuit_literalSize_le_input {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    NandTM2Framing.literalSize (rawExtCircuit p N) ≤ 504000 * (inputLength p N + 1) ^ 10 :=
  (NandTM2Framing.literalSize_le _).trans
    (rawExtLiteral_le_inputPolynomial _ _ _ (inputs_le_inputLength p N)
      (rawExtCircuit_gates_le_input p N))

/-- Actual encoded interpreter input, after the machine writes its own program. -/
theorem rawExtCircuit_encodedLength_le_input {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (inputLength p N) → Bool) :
    (NandTM2.encodeInput (rawExtCircuit p N) x).length ≤
      504001 * (inputLength p N + 1) ^ 10 := by
  rw [NandTM2.encodeInput_length]
  change inputLength p N + NandTM2Framing.literalSize (rawExtCircuit p N) ≤ _
  have hL : inputLength p N ≤ (inputLength p N + 1) ^ 10 :=
    (by omega : inputLength p N ≤ inputLength p N + 1).trans
      (le_self_pow (by omega : 1 ≤ inputLength p N + 1) (by decide : 10 ≠ 0))
  have hl := rawExtCircuit_literalSize_le_input p N
  omega

/-- Full control, including the serialized start label and all callback tables. -/
theorem rawExtCircuit_controlBits_le_input {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (ConcreteFramedVerifierTM2.controlBits (rawExtCircuit p N)).length ≤
      120000000000000 * (inputLength p N + 1) ^ 20 := by
  have h1 : 1 ≤ (inputLength p N + 1) ^ 10 := by
    have h : 0 < (inputLength p N + 1) ^ 10 := by positivity
    omega
  have hl := rawExtCircuit_literalSize_le_input p N
  have hb : NandTM2Framing.literalSize (rawExtCircuit p N) + 30 ≤
      504030 * (inputLength p N + 1) ^ 10 := by omega
  calc
    _ ≤ 434 * (NandTM2Framing.literalSize (rawExtCircuit p N) + 30) ^ 2 :=
      ConcreteFramedVerifierTM2.controlBits_bound _
    _ ≤ 434 * (504030 * (inputLength p N + 1) ^ 10) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
    _ = 110256068550600 * (inputLength p N + 1) ^ 20 := by
      generalize inputLength p N + 1 = u
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- Every initialization, framing, and interpreter transition is charged. -/
theorem rawExtCircuit_clock_le_input {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    NandTM2Framing.totalClock (rawExtCircuit p N) ≤
      7000000000000 * (inputLength p N + 1) ^ 20 := by
  have hL : inputLength p N ≤ (inputLength p N + 1) ^ 10 :=
    (by omega : inputLength p N ≤ inputLength p N + 1).trans
      (le_self_pow (by omega : 1 ≤ inputLength p N + 1) (by decide : 10 ≠ 0))
  have hl := rawExtCircuit_literalSize_le_input p N
  have hb : inputLength p N + NandTM2Framing.literalSize (rawExtCircuit p N) ≤
      504001 * (inputLength p N + 1) ^ 10 := by omega
  have ht := NandTM2Framing.totalClock_le (rawExtCircuit p N) (fun _ => false)
  simp only [List.length_ofFn] at ht
  calc
    _ ≤ 24 * (inputLength p N + NandTM2Framing.literalSize (rawExtCircuit p N)) ^ 2 := ht
    _ ≤ 24 * (504001 * (inputLength p N + 1) ^ 10) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
    _ = 6096408192024 * (inputLength p N + 1) ^ 20 := by
      generalize inputLength p N + 1 = u
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- The real machine returns literal original `RawScalarExt` on every ordinary
input, with the same time polynomial for every graph and all public parameters. -/
noncomputable def rawExtOutputsInInputTime {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (inputLength p N) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (rawExtCircuit p N))
      (List.ofFn x) (some (List.ofFn (rawExtBits p N x)))
      (7000000000000 * (inputLength p N + 1) ^ 20) where
  steps := NandTM2Framing.totalClock (rawExtCircuit p N)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, rawExtCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (rawExtCircuit p N) x).evals_in_steps
  steps_le_m := rawExtCircuit_clock_le_input p N

/-- Standard mathlib polytime on ordinary Boolean-vector encodings, with one
common polynomial independent of the fixed compiled public parameters. -/
noncomputable def rawExtComputableInInputPolyTime {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (inputLength p N)).encode
      (NandTM2.vectorEncoding n).encode (rawExtBits p N) where
  tm := NandTM2Framing.circuitMachine (rawExtCircuit p N)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 7000000000000 * (Polynomial.X + 1) ^ 20
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine (rawExtCircuit p N))
      (List.map id (List.ofFn x)) (some (List.map id (List.ofFn (rawExtBits p N x)))) _
    simpa [NandTM2.vectorEncoding] using rawExtOutputsInInputTime p N x

/-- One aggregate statement includes the complete graph, program, finite control,
and actual execution clock, all in total ordinary input length. -/
theorem rawExtCircuit_input_resources {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    let c := rawExtCircuit p N
    let L := inputLength p N
    c.gates ≤ 500 * (L + 1) ^ 5 ∧
      NandTM2Framing.literalSize c ≤ 504000 * (L + 1) ^ 10 ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ 120000000000000 * (L + 1) ^ 20 ∧
      NandTM2Framing.totalClock c ≤ 7000000000000 * (L + 1) ^ 20 :=
  ⟨rawExtCircuit_gates_le_input p N, rawExtCircuit_literalSize_le_input p N,
    rawExtCircuit_controlBits_le_input p N, rawExtCircuit_clock_le_input p N⟩

/-- A polynomial ordinary-input envelope suffices for actual nonuniform family
runs and full control. No independent clock, output, or gate-size assumption. -/
theorem rawExt_family_implementation {inputs wires : Nat → Nat}
    (p : ∀ N, PinnedProgram (inputs N) (wires N))
    (hL : WrapperResources.PolynomiallyBounded (fun N => inputLength (p N) N)) :
    ∃ clock control : WrapperResources.Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (rawExtCircuit (p N) N)).length ≤ control.eval N ∧
      ∀ x : Fin (inputLength (p N) N) → Bool,
        Nonempty (TM2OutputsInTime (NandTM2Framing.circuitMachine (rawExtCircuit (p N) N))
          (List.ofFn x) (some (List.ofFn (rawExtBits (p N) N x))) (clock.eval N)) := by
  have hg : WrapperResources.PolynomiallyBounded (fun N => (rawExtCircuit (p N) N).gates) := by
    apply WrapperResources.polynomiallyBounded_of_le
      (WrapperResources.polynomiallyBounded_mul (WrapperResources.polynomiallyBounded_const 500)
        (NandMachineFamilyResources.polynomiallyBounded_pow
          (WrapperResources.polynomiallyBounded_add hL
            (WrapperResources.polynomiallyBounded_const 1)) 5))
    exact fun N => rawExtCircuit_gates_le_input (p N) N
  have ho : WrapperResources.PolynomiallyBounded inputs :=
    WrapperResources.polynomiallyBounded_of_le hL (fun N => inputs_le_inputLength (p N) N)
  simpa only [rawExtCircuit_eval] using
    NandMachineFamilyResources.exists_polynomial_family_implementation
      (fun N => rawExtCircuit (p N) N) hL hg ho

end NuSeal.CompilerSignedPayload
