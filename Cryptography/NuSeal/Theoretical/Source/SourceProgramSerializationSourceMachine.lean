import Theoretical.Source.SourceProgramSerializationSource
import Theoretical.Source.SourceProgramSerializationSourceInput
import Theoretical.Source.SourceProgramSerializationSourceResources
import Theoretical.Source.SourceProgramSerializationTemplateGeneratorResources

/-!
# Executed exact source serialization with a binary menu and polynomial resources

All source entries, the full affine tape, the binary menu selector and the mask
are ordinary input bits. The entire generator, including expansion, compaction,
and original endpoint padding, has polynomial gates, actual TM2 execution and
complete finite control. Public-N uniform circuit generation remains separate.
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048

namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand SourceEncoding WrapperResources NandMachineFamilyResources

/-- Ordinary binary-menu source input, with the full unused affine rows retained. -/
def compactSourceGenerator (r d t B F : Nat) :
    Circuit (compactSourceDataLength r t (SourceEncoding.bitLength r d B))
      (SourcePaddingCircuit.descriptorLength r d t B) :=
  (compactSourceExpansionCircuit r t (SourceEncoding.bitLength r d B)).comp
    (sourceGenerator r d t B F)

theorem compactSourceGenerator_description {r d t : Nat} (B F : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    (compactSourceGenerator r d t B F).eval (compactSourceDataBits a h eta) =
      SourcePaddingCircuit.description B F (.source a h eta) := by
  rw [compactSourceGenerator, Circuit.eval_comp, compactSourceExpansionCircuit_eval,
    sourceGenerator_description]

def compactSourceMachine (r d t B F : Nat) : Turing.FinTM2 :=
  NandTM2Framing.circuitMachine (compactSourceGenerator r d t B F)

attribute [local irreducible] sourceGenerator compactSourceGenerator ordinarySourceTemplate
  Template.generator paddingGenerator

section Family
variable (r d t B F : Nat → Nat)
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d) (ht : PolynomiallyBounded t)
    (hb : PolynomiallyBounded (fun N => magnitudeWidth (B N)))

include hr hd ht hb in
theorem sourceCapacity_polynomiallyBounded :
    PolynomiallyBounded (fun N => SourcePaddingCircuit.capacity (r N) (d N) (t N) (B N)) := by
  have hn := source_wordLength_polynomiallyBounded r d B hr hd hb
  have hp := source_pad_polynomiallyBounded r d t B hr hd ht hb
  unfold SourcePaddingCircuit.capacity
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add hp (polynomiallyBounded_mul (polynomiallyBounded_const 4) hn))
      (polynomiallyBounded_mul
        (polynomiallyBounded_mul (polynomiallyBounded_const 2)
          (polynomiallyBounded_add hn (polynomiallyBounded_const 1)))
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 4) hn)
          (polynomiallyBounded_const 3)))) (polynomiallyBounded_const 2)

include hr hd ht hb in
theorem sourceDescriptorLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => SourcePaddingCircuit.descriptorLength (r N) (d N) (t N) (B N)) := by
  simp_rw [SourcePaddingCircuit.descriptorLength_polynomial]
  have hc := sourceCapacity_polynomiallyBounded r d t B hr hd ht hb
  have hn := source_wordLength_polynomiallyBounded r d B hr hd hb
  exact polynomiallyBounded_mul
    (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hc)
      (polynomiallyBounded_const 1))
    (polynomiallyBounded_add (polynomiallyBounded_add hn (polynomiallyBounded_const 2)) hc)

include hr hd ht hb in
theorem sourceGenerator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (sourceGenerator (r N) (d N) (t N) (B N) (F N)).gates) := by
  have hs := ordinarySourceTemplate_size_polynomiallyBounded r d t B F hr hd ht hb
  have hc := ordinarySourceTemplate_capacity_polynomiallyBounded r d t B F hr hd ht hb
  have hp := sourceCapacity_polynomiallyBounded r d t B hr hd ht hb
  have hn := source_wordLength_polynomiallyBounded r d B hr hd hb
  have htgen : PolynomiallyBounded (fun N =>
      ((ordinarySourceTemplate (r N) (d N) (t N) (B N) (F N)).generator
        (sourceDataSeed (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N)))).gates) :=
    polynomiallyBounded_of_le
      (polynomiallyBounded_mul (polynomiallyBounded_const 1000)
        (polynomiallyBounded_pow (polynomiallyBounded_add hs (polynomiallyBounded_const 1)) 6))
      (fun N => Template.generator_gates_le _ _)
  have hpad : PolynomiallyBounded (fun N =>
      (paddingGenerator (SourceEncoding.bitLength (r N) (d N) (B N)+2)
        (ordinarySourceTemplate (r N) (d N) (t N) (B N) (F N)).capacity
        (SourcePaddingCircuit.capacity (r N) (d N) (t N) (B N))).gates) := by
    apply polynomiallyBounded_of_le (g := fun N => 3+
      (2*SourcePaddingCircuit.capacity (r N) (d N) (t N) (B N)+1)*
      (SourceEncoding.bitLength (r N) (d N) (B N)+2+SourcePaddingCircuit.capacity (r N) (d N) (t N) (B N))*
      (5*(ordinarySourceTemplate (r N) (d N) (t N) (B N) (F N)).capacity+10))
    · exact polynomiallyBounded_add (polynomiallyBounded_const 3)
        (polynomiallyBounded_mul
          (polynomiallyBounded_mul
            (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hp)
              (polynomiallyBounded_const 1))
            (polynomiallyBounded_add (polynomiallyBounded_add hn (polynomiallyBounded_const 2)) hp))
          (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 5) hc)
            (polynomiallyBounded_const 10)))
    · intro N
      exact paddingGenerator_gates_le_polynomial _ _ _
  simpa only [sourceGenerator, Circuit.gates_comp] using polynomiallyBounded_add htgen hpad

include hr hd ht hb in
theorem compactSourceGenerator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (compactSourceGenerator (r N) (d N) (t N) (B N) (F N)).gates) := by
  have hn := source_wordLength_polynomiallyBounded r d B hr hd hb
  simpa only [compactSourceGenerator, Circuit.gates_comp] using
    polynomiallyBounded_add (compactSourceExpansionCircuit_polynomiallyBounded r t _ hn)
      (sourceGenerator_gates_polynomiallyBounded r d t B F hr hd ht hb)

include hr hd ht hb in
/-- Quantifiers fix the machine and its full control before all private/random data. -/
theorem compactSourceMachine_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (compactSourceGenerator (r N) (d N) (t N) (B N) (F N))).length ≤ control.eval N ∧
      ∀ (a : SourcePaddingCircuit.Instance (r N) (t N))
        (h : IsolationOutcome (SourceEncoding.bitLength (r N) (d N) (B N)))
        (eta : BinaryWord (SourceEncoding.bitLength (r N) (d N) (B N))),
        Nonempty (Turing.TM2OutputsInTime (compactSourceMachine (r N) (d N) (t N) (B N) (F N))
          (List.ofFn (compactSourceDataBits a h eta))
          (some (List.ofFn (SourcePaddingCircuit.description (B N) (F N) (.source a h eta))))
          (clock.eval N)) := by
  obtain ⟨clock, control, hh⟩ := exists_polynomial_family_implementation
    (fun N => compactSourceGenerator (r N) (d N) (t N) (B N) (F N))
    (compactSourceDataLength_polynomiallyBounded r t _ hr ht
      (source_wordLength_polynomiallyBounded r d B hr hd hb))
    (compactSourceGenerator_gates_polynomiallyBounded r d t B F hr hd ht hb)
    (sourceDescriptorLength_polynomiallyBounded r d t B hr hd ht hb)
  refine ⟨clock, control, fun N => ⟨(hh N).1, fun a h eta => ?_⟩⟩
  simpa only [compactSourceMachine, compactSourceGenerator_description] using
    (hh N).2 (compactSourceDataBits a h eta)

end Family

end NuSeal.SourceProgramSerialization
