import Theoretical.Source.SourceProgramSerializationProgram
import Theoretical.Source.SourceProgramSerializationResources

/-!
# One polynomial ordinary-bit machine for both original compiler branches

The branch tag, source matrix, full affine tape, binary menu, mask, and raw point
are data. One public-dimension-fixed machine produces the original descriptor
of either branch at the unchanged common capacity. All gates, actual execution
steps and the complete serialized control are included in polynomial bounds.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand SourceEncoding WrapperResources NandMachineFamilyResources

attribute [local irreducible] programGenerator compactSourceGenerator sourceGenerator
  ordinarySourceTemplate Template.generator paddingGenerator

/-- This single machine is chosen before the branch tag or any source/point data. -/
def programMachine (r d t B F : Nat) : Turing.FinTM2 :=
  NandTM2Framing.circuitMachine (programGenerator r d t B F)

/-- Exact final output stack on the complete ordinary-bit encoding. -/
def programOutputs (r d t B F : Nat)
    (p : SourceProgram (SourcePaddingCircuit.Instance r t) (SourceEncoding.bitLength r d B)) :
    Turing.TM2OutputsInTime (programMachine r d t B F) (List.ofFn (programBits p))
      (some (List.ofFn (SourcePaddingCircuit.description B F p)))
      (NandTM2Framing.totalClock (programGenerator r d t B F)) := by
  have h := NandTM2Framing.outputsInExactTime (programGenerator r d t B F) (programBits p)
  rw [programGenerator_description] at h
  exact h

section Family
variable (r d t B F : Nat → Nat)
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d) (ht : PolynomiallyBounded t)
    (hb : PolynomiallyBounded (fun N => magnitudeWidth (B N)))

include hr hd ht hb in
theorem programDataLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => programDataLength (r N) (t N)
      (SourceEncoding.bitLength (r N) (d N) (B N))) := by
  have hn := source_wordLength_polynomiallyBounded r d B hr hd hb
  exact polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_add (compactSourceDataLength_polynomiallyBounded r t _ hr ht hn) hn)

include hr hd ht hb in
theorem programGenerator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (programGenerator (r N) (d N) (t N) (B N) (F N)).gates) := by
  have hn := source_wordLength_polynomiallyBounded r d B hr hd hb
  have hsrc := compactSourceGenerator_gates_polynomiallyBounded r d t B F hr hd ht hb
  have hdesc := sourceDescriptorLength_polynomiallyBounded r d t B hr hd ht hb
  have hpt := point_selectorBound_polynomiallyBounded _ hn
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add hsrc (polynomiallyBounded_const 3))
        (polynomiallyBounded_mul hdesc hpt))
      (polynomiallyBounded_mul (polynomiallyBounded_const 8) hdesc))
  intro N
  exact programGenerator_gates_le _ _ _ _ _

include hr hd ht hb in
/-- One fixed machine, full control, and runtime bounds, followed by all programs. -/
theorem programMachine_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (programGenerator (r N) (d N) (t N) (B N) (F N))).length ≤ control.eval N ∧
      ∀ p : SourceProgram (SourcePaddingCircuit.Instance (r N) (t N))
        (SourceEncoding.bitLength (r N) (d N) (B N)),
        Nonempty (Turing.TM2OutputsInTime (programMachine (r N) (d N) (t N) (B N) (F N))
          (List.ofFn (programBits p)) (some (List.ofFn (SourcePaddingCircuit.description (B N) (F N) p)))
          (clock.eval N)) := by
  obtain ⟨clock, control, hh⟩ := exists_polynomial_family_implementation
    (fun N => programGenerator (r N) (d N) (t N) (B N) (F N))
    (programDataLength_polynomiallyBounded r d t B hr hd ht hb)
    (programGenerator_gates_polynomiallyBounded r d t B F hr hd ht hb)
    (sourceDescriptorLength_polynomiallyBounded r d t B hr hd ht hb)
  refine ⟨clock, control, fun N => ⟨(hh N).1, fun p => ?_⟩⟩
  simpa only [programMachine,programGenerator_description] using (hh N).2 (programBits p)

end Family
end NuSeal.SourceProgramSerialization
