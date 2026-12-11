import Theoretical.Circuits.NandMachineFamilyResources

set_option backward.isDefEq.respectTransparency false

/-!
# Actual common source-verifier machine-family resources

Polynomial source dimensions and magnitude-bit widths suffice. Source matrices
and thresholds remain ordinary descriptor data; the common graph is charged to
the machine's complete finite control, with its real framing execution cost.
The family-size statement does not assert uniform circuit generation or grant
cryptographic adversary-class admissibility.
-/
set_option maxRecDepth 2048

set_option maxHeartbeats 4000000

namespace NuSeal.NandMachineFamilyResources
open NandArithmetic WrapperResources

section SourceFamily
variable (r d t B : Nat → Nat)
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d)
    (ht : PolynomiallyBounded t)
    (hb : PolynomiallyBounded (fun N => SourceEncoding.magnitudeWidth (B N)))

include hr hd hb in
theorem source_wordLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => SourceEncoding.bitLength (r N) (d N) (B N)) := by
  unfold SourceEncoding.bitLength
  exact polynomiallyBounded_mul (polynomiallyBounded_mul hr hd)
    (polynomiallyBounded_add hb (polynomiallyBounded_const 1))

include hr hd hb in
theorem source_inputs_polynomiallyBounded :
    PolynomiallyBounded (fun N => SourceCircuit.inputs (r N) (d N) (B N)) :=
  polynomiallyBounded_add (source_wordLength_polynomiallyBounded r d B hr hd hb)
    (polynomiallyBounded_const 2)

include hr hd ht hb in
/-- Derives the source Pad from the actual arithmetic circuit's closed formula. -/
theorem source_pad_polynomiallyBounded :
    PolynomiallyBounded (fun N => SourceCircuit.sourcePad (r N) (d N) (t N) (B N)) := by
  simp_rw [SourceCircuit.sourcePad_polynomial]
  exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_mul hr hd)
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 40) hb)
    (polynomiallyBounded_const 7))) (polynomiallyBounded_mul (polynomiallyBounded_mul ht hd)
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_const 4) (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_add hr (polynomiallyBounded_const 1)) (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb)
    (polynomiallyBounded_const 3)) (polynomiallyBounded_mul (polynomiallyBounded_const 19)
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb) (polynomiallyBounded_mul hr hd)) hr)
    (polynomiallyBounded_const 2))))) (polynomiallyBounded_const 1))) (polynomiallyBounded_mul
    (polynomiallyBounded_const 40) (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb)
    (polynomiallyBounded_mul hr hd)) hr) (polynomiallyBounded_const 2)))) (polynomiallyBounded_const
    4)))) (polynomiallyBounded_mul (polynomiallyBounded_mul hr hd) (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_mul
    (polynomiallyBounded_const 21) hb) (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_const 2) hb) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 3))
    (polynomiallyBounded_mul (polynomiallyBounded_const 19) (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul
    (polynomiallyBounded_const 2) hb) (polynomiallyBounded_mul hr hd)) hr)
    (polynomiallyBounded_const 2)))))) (polynomiallyBounded_mul (polynomiallyBounded_const 20)
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb) (polynomiallyBounded_mul hr hd)) hr)
    (polynomiallyBounded_const 2)))) (polynomiallyBounded_const 6))

include hr hd ht hb in
/-- The universal source descriptor is data; its actual bit length is polynomial. -/
theorem source_descriptionLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => SourceCircuitCompiler.descriptionLength
      (r N) (d N) (t N) (B N)) := by
  simp_rw [SourceCircuitCompiler.descriptionLength_polynomial]
  have hi := source_inputs_polynomiallyBounded r d B hr hd hb
  have hp := source_pad_polynomiallyBounded r d t B hr hd ht hb
  exact polynomiallyBounded_mul
    (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) hp) (polynomiallyBounded_const 1))
    (polynomiallyBounded_add hi hp)

include hr hd ht hb in
theorem source_commonInputs_polynomiallyBounded :
    PolynomiallyBounded (fun N => SourceCircuitCompiler.descriptionLength
      (r N) (d N) (t N) (B N) + (SourceEncoding.bitLength (r N) (d N) (B N) + 2)) :=
  polynomiallyBounded_add
    (source_descriptionLength_polynomiallyBounded r d t B hr hd ht hb)
    (source_inputs_polynomiallyBounded r d B hr hd hb)

include hr hd ht hb in
/-- Includes every NAND gate of the common universal source checker. -/
theorem source_commonGates_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N)).gates) := by
  have hi := source_inputs_polynomiallyBounded r d B hr hd hb
  have hp := source_pad_polynomiallyBounded r d t B hr hd ht hb
  apply polynomiallyBounded_of_le (g := fun N =>
    SourceCircuit.sourcePad (r N) (d N) (t N) (B N) *
      (6 * (SourceCircuit.inputs (r N) (d N) (B N) +
        SourceCircuit.sourcePad (r N) (d N) (t N) (B N)) ^ 2 +
      16 * (SourceCircuit.inputs (r N) (d N) (B N) +
        SourceCircuit.sourcePad (r N) (d N) (t N) (B N)) + 5) +
      (3 * (SourceCircuit.inputs (r N) (d N) (B N) +
        SourceCircuit.sourcePad (r N) (d N) (t N) (B N)) ^ 2 +
      8 * (SourceCircuit.inputs (r N) (d N) (B N) +
        SourceCircuit.sourcePad (r N) (d N) (t N) (B N)) + 4))
  · have hsum := polynomiallyBounded_add hi hp
    have hsquare := polynomiallyBounded_pow hsum 2
    exact polynomiallyBounded_add
      (polynomiallyBounded_mul hp
        (polynomiallyBounded_add
          (polynomiallyBounded_add
            (polynomiallyBounded_mul (polynomiallyBounded_const 6) hsquare)
            (polynomiallyBounded_mul (polynomiallyBounded_const 16) hsum))
          (polynomiallyBounded_const 5)))
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_const 3) hsquare)
          (polynomiallyBounded_mul (polynomiallyBounded_const 8) hsum))
        (polynomiallyBounded_const 4))
  · intro N
    exact SourceCircuitCompiler.commonGraph_gates_le (r N) (d N) (t N) (B N)

include hr hd ht hb in
theorem source_commonClock_polynomiallyBounded :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock
      (SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N))) :=
  totalClock_polynomiallyBounded _ (source_commonInputs_polynomiallyBounded r d t B hr hd ht hb)
    (source_commonGates_polynomiallyBounded r d t B hr hd ht hb) (polynomiallyBounded_const 1)

include hr hd ht hb in
/-- The exact wire count can feed the generated-parameter family theorems. -/
theorem source_commonWires_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N)).wires) := by
  apply polynomiallyBounded_of_le (polynomiallyBounded_add
    (source_commonInputs_polynomiallyBounded r d t B hr hd ht hb)
    (source_commonGates_polynomiallyBounded r d t B hr hd ht hb))
  intro N
  exact (SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N)).program.wire_count.le

include hr hd ht hb in
theorem source_commonControl_polynomiallyBounded :
    PolynomiallyBounded (fun N => (ConcreteFramedVerifierTM2.controlBits
      (SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N))).length) :=
  controlBits_polynomiallyBounded _ (source_commonInputs_polynomiallyBounded r d t B hr hd ht hb)
    (source_commonGates_polynomiallyBounded r d t B hr hd ht hb) (polynomiallyBounded_const 1)

section
attribute [local irreducible] SourceCircuitCompiler.commonCircuit

include hr hd ht hb in
/-- Actual source checking on the original raw word and the complete descriptor.
The same monomials apply to every source matrix, threshold, and candidate word. -/
theorem source_common_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N))).length ≤ control.eval N ∧
      ∀ (F : Nat) (S : Fin (t N) → Fin (r N) → Int), BinaryMatrix S →
        ∀ u : BinaryWord (SourceEncoding.bitLength (r N) (d N) (B N)),
          Nonempty (Turing.TM2OutputsInTime
            (NandTM2Framing.circuitMachine
              (SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N)))
            (List.ofFn (Compiler.evaluatorInputs
              (SourceCircuitCompiler.description (d := d N) (B N) F S)
              (fun i => SourceEncoding.bitToBool (u i))))
            (some [SourceEncoding.sourceVerifier (B N) F S u]) (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N))
    (source_commonInputs_polynomiallyBounded r d t B hr hd ht hb)
    (source_commonGates_polynomiallyBounded r d t B hr hd ht hb) (polynomiallyBounded_const 1)
  refine ⟨clock, control, fun N => ⟨(h N).1, fun F S hS u => ?_⟩⟩
  have he : (SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N)).eval
      (Compiler.evaluatorInputs (SourceCircuitCompiler.description (d := d N) (B N) F S)
        (fun i => SourceEncoding.bitToBool (u i))) 0 =
      SourceEncoding.sourceVerifier (B N) F S u :=
    SourceCircuitCompiler.commonGraph_eval_binaryWord (B N) F S hS u
  have hrun := (h N).2 (Compiler.evaluatorInputs
    (SourceCircuitCompiler.description (d := d N) (B N) F S)
    (fun i => SourceEncoding.bitToBool (u i)))
  have hout : List.ofFn
      ((SourceCircuitCompiler.commonCircuit (r N) (d N) (t N) (B N)).eval
        (Compiler.evaluatorInputs (SourceCircuitCompiler.description (d := d N) (B N) F S)
          (fun i => SourceEncoding.bitToBool (u i)))) =
      [SourceEncoding.sourceVerifier (B N) F S u] := by
    simp only [List.ofFn_succ, List.ofFn_zero, he]
  rw [hout] at hrun
  exact hrun

end
end SourceFamily
end NuSeal.NandMachineFamilyResources
