import Theoretical.Source.SourceProgramSerializationPointCircuit
import Theoretical.Source.SourcePaddingCircuitOriginal

/-!
# Measured execution and complete control of the dynamic point serializer

These bounds charge the gates of the descriptor-generation circuit itself,
then use the proved ordinary-bit framing/interpreter execution. Descriptor
length alone is never used as an assumed generation-time bound.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand WrapperResources NandMachineFamilyResources

attribute [local irreducible] pointGenerator pointDescriptor

section Family
variable (n t : Nat → Nat) (seed : ∀ N, Fin (n N))
    (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t)

include hn ht in
theorem point_descriptionBits_polynomiallyBounded :
    PolynomiallyBounded (fun N => descriptionBits (n N+2) (t N)) := by
  simp_rw [descriptionBits_polynomial]
  repeat first
    | assumption
    | exact polynomiallyBounded_const _
    | apply polynomiallyBounded_add
    | apply polynomiallyBounded_mul

include hn in
theorem point_selectorBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => pointSelectorBound (n N)) := by
  have h1 := polynomiallyBounded_add hn (polynomiallyBounded_const 1)
  have hb : PolynomiallyBounded (fun N => falseCountEqBound (n N)) := by
    unfold falseCountEqBound
    exact polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_const 38) (polynomiallyBounded_pow hn 2))
        (polynomiallyBounded_mul (polynomiallyBounded_const 42) hn))
      (polynomiallyBounded_const 4)
  unfold pointSelectorBound
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_mul hn h1)
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb)
          (polynomiallyBounded_const 12)))
      (polynomiallyBounded_mul h1 (polynomiallyBounded_add hb (polynomiallyBounded_const 3))))
    (polynomiallyBounded_const 3)

include hn ht in
theorem point_generatorGates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (pointGenerator (n N) (t N) (seed N)).gates) := by
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_add (polynomiallyBounded_const 3)
      (polynomiallyBounded_mul (point_descriptionBits_polynomiallyBounded n t hn ht)
        (point_selectorBound_polynomiallyBounded n hn)))
  intro N
  exact pointGenerator_gates_le _ _ _

include hn ht in
/-- One machine is fixed before the target word; all target bits enter its tape.
The bound includes actual generator execution and its entire finite control. -/
theorem point_descriptor_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (pointGenerator (n N) (t N) (seed N))).length ≤
        control.eval N ∧
      ∀ x : Fin (n N) → Bool,
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (pointGenerator (n N) (t N) (seed N)))
          (List.ofFn x) (some (List.ofFn (pointDescriptor (n N) (t N) x).bits)) (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => pointGenerator (n N) (t N) (seed N)) hn
    (point_generatorGates_polynomiallyBounded n t seed hn ht)
    (point_descriptionBits_polynomiallyBounded n t hn ht)
  refine ⟨clock, control, fun N => ⟨(h N).1, fun x => ?_⟩⟩
  simpa only [pointGenerator_eval] using (h N).2 x

end Family

/-- Harmless total extension below the original family's minimum parameter. -/
noncomputable def sourceFamilyLength (N : Nat) : Nat :=
  if h : 16 ≤ N then SourcePaddingCircuit.originalLength N h else 1

noncomputable def sourceFamilyCapacity (N : Nat) : Nat :=
  if h : 16 ≤ N then SourcePaddingCircuit.originalCapacity N h else 0

theorem originalLength_pos (N : Nat) (h : 16 ≤ N) :
    0 < SourcePaddingCircuit.originalLength N h := by
  unfold SourcePaddingCircuit.originalLength SourceEncoding.bitLength
  have hN : 0 < N := by omega
  positivity

theorem sourceFamilyLength_pos (N : Nat) : 0 < sourceFamilyLength N := by
  unfold sourceFamilyLength
  split_ifs with h
  · exact originalLength_pos N h
  · decide

noncomputable def sourceFamilySeed (N : Nat) : Fin (sourceFamilyLength N) :=
  ⟨0, sourceFamilyLength_pos N⟩

theorem sourceFamilyLength_polynomiallyBounded : PolynomiallyBounded sourceFamilyLength := by
  refine ⟨⟨1280, 3⟩, fun N => ?_⟩
  change sourceFamilyLength N ≤ 1280*(N+1)^3
  unfold sourceFamilyLength
  split_ifs with h
  · exact SourcePaddingCircuit.originalLength_le_monomial N h
  · have hp : 1 ≤ (N+1)^3 := Nat.one_le_pow _ _ (by omega)
    omega

theorem sourceFamilyCapacity_polynomiallyBounded : PolynomiallyBounded sourceFamilyCapacity := by
  refine ⟨⟨28000000, 6⟩, fun N => ?_⟩
  change sourceFamilyCapacity N ≤ 28000000*(N+1)^6
  unfold sourceFamilyCapacity
  split_ifs with h
  · exact SourcePaddingCircuit.originalCapacity_le_monomial N h
  · omega

/-- The public circuit family uses exactly the original source/point capacity. -/
noncomputable def originalPointGenerator (N : Nat) :
    Circuit (sourceFamilyLength N) (descriptionBits (sourceFamilyLength N+2) (sourceFamilyCapacity N)) :=
  pointGenerator (sourceFamilyLength N) (sourceFamilyCapacity N) (sourceFamilySeed N)

theorem originalPointGenerator_resources :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (originalPointGenerator N)).length ≤ control.eval N ∧
      ∀ x : Fin (sourceFamilyLength N) → Bool,
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (originalPointGenerator N))
          (List.ofFn x)
          (some (List.ofFn (pointDescriptor (sourceFamilyLength N) (sourceFamilyCapacity N) x).bits))
          (clock.eval N)) :=
  point_descriptor_family_implementation sourceFamilyLength sourceFamilyCapacity sourceFamilySeed
    sourceFamilyLength_polynomiallyBounded sourceFamilyCapacity_polynomiallyBounded

/-- Fully numerical envelopes permit dependent public arities without casts. -/
def pointGateBound (n t : Nat) := 3 + descriptionBits (n+2) t * pointSelectorBound n

def pointLiteralBound (n t : Nat) :=
  n + pointGateBound n t * (2*(n+pointGateBound n t)+3) +
    descriptionBits (n+2) t * (n+pointGateBound n t+2) + 3

def pointClockBound (n t : Nat) := 24*(n+pointLiteralBound n t)^2

def pointControlBound (n t : Nat) := 434*(pointLiteralBound n t+30)^2

theorem pointGenerator_literal_le (n t : Nat) (seed : Fin n) :
    NandTM2Framing.literalSize (pointGenerator n t seed) ≤ pointLiteralBound n t := by
  apply (NandTM2Framing.literalSize_le _).trans
  have hg := pointGenerator_gates_le n t seed
  change (pointGenerator n t seed).gates ≤ pointGateBound n t at hg
  unfold pointLiteralBound
  gcongr

theorem pointGenerator_clock_le (n t : Nat) (seed : Fin n) :
    NandTM2Framing.totalClock (pointGenerator n t seed) ≤ pointClockBound n t := by
  have h := NandTM2Framing.totalClock_le (pointGenerator n t seed) (fun _ => false)
  simp only [List.length_ofFn] at h
  apply h.trans
  unfold pointClockBound
  gcongr
  exact pointGenerator_literal_le n t seed

theorem pointGenerator_control_le (n t : Nat) (seed : Fin n) :
    (ConcreteFramedVerifierTM2.controlBits (pointGenerator n t seed)).length ≤ pointControlBound n t := by
  apply (ConcreteFramedVerifierTM2.controlBits_bound _).trans
  unfold pointControlBound
  gcongr
  exact pointGenerator_literal_le n t seed

theorem pointLiteralBound_polynomiallyBounded (n t : Nat → Nat)
    (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (fun N => pointLiteralBound (n N) (t N)) := by
  have hd := point_descriptionBits_polynomiallyBounded n t hn ht
  have hg : PolynomiallyBounded (fun N => pointGateBound (n N) (t N)) :=
    polynomiallyBounded_add (polynomiallyBounded_const 3)
      (polynomiallyBounded_mul hd (point_selectorBound_polynomiallyBounded n hn))
  have hnG := polynomiallyBounded_add hn hg
  unfold pointLiteralBound
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add hn (polynomiallyBounded_mul hg
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hnG)
          (polynomiallyBounded_const 3))))
      (polynomiallyBounded_mul hd (polynomiallyBounded_add hnG (polynomiallyBounded_const 2))))
    (polynomiallyBounded_const 3)

theorem pointClockBound_polynomiallyBounded (n t : Nat → Nat)
    (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (fun N => pointClockBound (n N) (t N)) :=
  polynomiallyBounded_mul (polynomiallyBounded_const 24)
    (polynomiallyBounded_pow (polynomiallyBounded_add hn
      (pointLiteralBound_polynomiallyBounded n t hn ht)) 2)

theorem pointControlBound_polynomiallyBounded (n t : Nat → Nat)
    (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (fun N => pointControlBound (n N) (t N)) :=
  polynomiallyBounded_mul (polynomiallyBounded_const 434)
    (polynomiallyBounded_pow (polynomiallyBounded_add
      (pointLiteralBound_polynomiallyBounded n t hn ht) (polynomiallyBounded_const 30)) 2)

end NuSeal.SourceProgramSerialization
