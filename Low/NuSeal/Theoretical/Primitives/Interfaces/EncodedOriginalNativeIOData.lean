import Theoretical.Transfer.Encoded.EncodedNativeIOFramingResources

/-! One native classical obfuscator and its actually constructed source/gcIO
specializations. Native circuit dimensions and output lengths are bounded by
the algorithm's measured resources. Local polynomial resources follow from
explicit representation fits and the genuine polynomial role map. No extra
source/gcIO law identity or whole-wrapper resource assumption is introduced. -/
noncomputable section
namespace NuSeal.EncodedOriginalNativeIOBounds
open NandArithmetic UniversalNand EncodedSourceIOPins WrapperResources FiniteRealLaw

structure IOFamily where
  nativeInputs : Nat → Nat
  nativeGates : Nat → Nat
  nativeCodeWidth : Nat → Nat
  seed : ∀ lam, Fin (nativeInputs lam)
  three_le_gates : ∀ lam, 3 ≤ nativeGates lam
  obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*descriptionBits (nativeInputs lam) (nativeGates lam)) nativeCodeWidth
  polynomial : ClassicalOracleBackend.PolynomialFamily obfuscate

namespace IOFamily

theorem nativeInputs_poly (native : IOFamily) : PolynomiallyBounded native.nativeInputs := by
  apply polynomiallyBounded_of_le native.polynomial
  intro lam
  have hdesc : native.nativeInputs lam ≤
      3*descriptionBits (native.nativeInputs lam) (native.nativeGates lam) := by
    rw [descriptionBits_polynomial]
    nlinarith
  unfold ClassicalOracleBackend.measuredResource
  dsimp only
  omega

theorem nativeGates_poly (native : IOFamily) : PolynomiallyBounded native.nativeGates := by
  apply polynomiallyBounded_of_le native.polynomial
  intro lam
  have hdesc : native.nativeGates lam ≤
      3*descriptionBits (native.nativeInputs lam) (native.nativeGates lam) := by
    rw [descriptionBits_polynomial]
    nlinarith
  unfold ClassicalOracleBackend.measuredResource
  dsimp only
  omega

theorem nativeCodeWidth_poly (native : IOFamily) : PolynomiallyBounded native.nativeCodeWidth := by
  apply polynomiallyBounded_of_le native.polynomial
  intro lam
  unfold ClassicalOracleBackend.measuredResource
  omega

def sourceProgram (native : IOFamily) (role : Nat → Nat) {n t : Nat → Nat}
    (seed : ∀ N, Fin (n N))
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+t N ≤ native.nativeGates (role N)) (N : Nat) :
    ClassicalOracleBackend.Primitive (descriptionBits (n N+2) (t N)) (native.nativeCodeWidth (role N)) :=
  EncodedNativeIOFraming.sourceProgram (seed N) (inputFits N) (gateFits N)
    (native.obfuscate (role N)) (Circuit.select id)

def gcProgram (native : IOFamily) (role : Nat → Nat) {n t : Nat → Nat}
    (seed : ∀ N, Fin (n N))
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+t N ≤ native.nativeGates (role N)) (N : Nat) :
    ClassicalOracleBackend.Primitive (3*descriptionBits (n N+2) (t N)) (native.nativeCodeWidth (role N)) :=
  EncodedNativeIOFraming.gcProgram (seed N) (inputFits N) (gateFits N)
    (native.obfuscate (role N)) (Circuit.select id)

/-- The source uses exactly the native output bitstring, with no assumed
specialization equality or output decoding algorithm. -/
theorem sourceProgram_law (native : IOFamily) (role : Nat → Nat) {n t : Nat → Nat}
    (seed : ∀ N, Fin (n N))
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+t N ≤ native.nativeGates (role N))
    (N : Nat) (code : Code (n N+2) (t N)) :
    (native.sourceProgram role seed inputFits gateFits N).law code.serialize.bits =
      (native.obfuscate (role N)).law (codeVectorBits
        (EncodedNativeIOFraming.sourceCode (seed N) (inputFits N) (gateFits N) code)) := by
  rw [sourceProgram, EncodedNativeIOFraming.sourceProgram_law]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, Circuit.eval_select, Function.comp_id]

/-- Exact equality for the full three-code gcIO descriptor, including all
observable output bits rather than only an Option-decoded result. -/
theorem gcProgram_law (native : IOFamily) (role : Nat → Nat) {n t : Nat → Nat}
    (seed : ∀ N, Fin (n N))
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+t N ≤ native.nativeGates (role N))
    (N : Nat) (code : Fin 3 → Code (n N+2) (t N)) :
    (native.gcProgram role seed inputFits gateFits N).law (codeVectorBits code) =
      (native.obfuscate (role N)).law (codeVectorBits
        (EncodedNativeIOFraming.gcCode (seed N) (inputFits N) (gateFits N) code)) := by
  rw [gcProgram, EncodedNativeIOFraming.gcProgram_law]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, Circuit.eval_select, Function.comp_id]

theorem sourceProgram_polynomialFamily (native : IOFamily) (role : Nat → Nat)
    (hrole : PolynomiallyBounded role) {n t : Nat → Nat}
    (seed : ∀ N, Fin (n N))
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+t N ≤ native.nativeGates (role N)) :
    ClassicalOracleBackend.PolynomialFamily (native.sourceProgram role seed inputFits gateFits) := by
  have hn := polynomiallyBounded_comp native.nativeInputs_poly hrole
  have ht := polynomiallyBounded_comp native.nativeGates_poly hrole
  have hnLocal : PolynomiallyBounded n := polynomiallyBounded_of_le hn inputFits
  have htLocal : PolynomiallyBounded t := polynomiallyBounded_of_le ht (fun N => by
    have h := gateFits N
    omega)
  exact EncodedNativeIOFraming.sourceProgram_polynomialFamily
    n t (fun N => native.nativeInputs (role N)) (fun N => native.nativeGates (role N))
    seed inputFits gateFits hnLocal htLocal hn ht
    (fun N => native.obfuscate (role N)) (fun _ => Circuit.select id)
    (EncodedNativeIOFraming.native_family_at_role native.obfuscate native.polynomial role hrole)
    (polynomiallyBounded_comp native.nativeCodeWidth_poly hrole) (polynomiallyBounded_const 0)

theorem gcProgram_polynomialFamily (native : IOFamily) (role : Nat → Nat)
    (hrole : PolynomiallyBounded role) {n t : Nat → Nat}
    (seed : ∀ N, Fin (n N))
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+t N ≤ native.nativeGates (role N)) :
    ClassicalOracleBackend.PolynomialFamily (native.gcProgram role seed inputFits gateFits) := by
  have hn := polynomiallyBounded_comp native.nativeInputs_poly hrole
  have ht := polynomiallyBounded_comp native.nativeGates_poly hrole
  have hnLocal : PolynomiallyBounded n := polynomiallyBounded_of_le hn inputFits
  have htLocal : PolynomiallyBounded t := polynomiallyBounded_of_le ht (fun N => by
    have h := gateFits N
    omega)
  exact EncodedNativeIOFraming.gcProgram_polynomialFamily
    n t (fun N => native.nativeInputs (role N)) (fun N => native.nativeGates (role N))
    seed inputFits gateFits hnLocal htLocal hn ht
    (fun N => native.obfuscate (role N)) (fun _ => Circuit.select id)
    (EncodedNativeIOFraming.native_family_at_role native.obfuscate native.polynomial role hrole)
    (polynomiallyBounded_comp native.nativeCodeWidth_poly hrole) (polynomiallyBounded_const 0)

end IOFamily
end NuSeal.EncodedOriginalNativeIOBounds

#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.nativeInputs_poly
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.nativeGates_poly
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.nativeCodeWidth_poly
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.sourceProgram
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.gcProgram
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.sourceProgram_law
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.gcProgram_law
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.sourceProgram_polynomialFamily
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.gcProgram_polynomialFamily
