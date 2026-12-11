import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationResources
import Theoretical.Transfer.OriginalOuterCorrectnessHonest

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Exact finite serialization of the full retained original key-generation
sample. The source code and compiler tape are retained here for a literal
round trip, although both are already public. No equivalence with arbitrary
usable private keys is asserted. -/
noncomputable section
namespace NuSeal.EncodedExactRecovery
open EncodedOriginalPayload EncodedOriginalPublicGeneration
open InnerMatrixScheme SourceEncoding

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N receiverTape : Nat)

/-- Every retained field following the planted point. -/
def retainedTail : Nat := s + (tapeWidth g N + CompiledPublicData.length g N * receiverTape)
def retainedWidth : Nat := a + retainedTail g N receiverTape

abbrev RetainedSample := BinaryWord a × (CompiledPublicData.Code s ×
  (CompiledPublicData.Tape g N × (KeyTape (Generated.config g N) ×
    (Fin (CompiledPublicData.length g N) → Bits receiverTape))))

def encodeRetained (sample : RetainedSample g N receiverTape) : Bits (retainedWidth g N receiverTape) :=
  Fin.append (fun i => bitToBool (sample.1 i)) (Fin.append sample.2.1
    (Fin.append (encodeTape g N (sample.2.2.1,sample.2.2.2.1)) (flattenBlocks sample.2.2.2.2)))

def decodeRetained (out : Bits (retainedWidth g N receiverTape)) : RetainedSample g N receiverTape :=
  ((fun i => boolToBit (out (i.castAdd (retainedTail g N receiverTape)))),
    (fun i => out ((i.castAdd (tapeWidth g N + CompiledPublicData.length g N*receiverTape)).natAdd a)),
    (decodeTape g N (fun i => out (((i.castAdd (CompiledPublicData.length g N*receiverTape)).natAdd s).natAdd a))).1,
    (decodeTape g N (fun i => out (((i.castAdd (CompiledPublicData.length g N*receiverTape)).natAdd s).natAdd a))).2,
    fun i j => out ((((finProdFinEquiv (i,j)).natAdd (tapeWidth g N)).natAdd s).natAdd a))

@[simp] theorem decodeRetained_encode (sample : RetainedSample g N receiverTape) :
    decodeRetained g N receiverTape (encodeRetained g N receiverTape sample) = sample := by
  simp [decodeRetained, encodeRetained, flattenBlocks]

theorem encodeRetained_injective : Function.Injective (encodeRetained g N receiverTape) := by
  intro x y h
  have := congrArg (decodeRetained g N receiverTape) h
  simpa only [decodeRetained_encode] using this

/-- The exact planted-point prefix of any attacker output. -/
def outputPoint (tail : Nat) (out : Bits (a+tail)) : Bits a := fun i => out (i.castAdd tail)

@[simp] theorem outputPoint_encode (sample : RetainedSample g N receiverTape) :
    outputPoint (retainedTail g N receiverTape) (encodeRetained g N receiverTape sample) =
      fun i => bitToBool (sample.1 i) := by
  funext i
  simp [outputPoint, encodeRetained]

/-- Exact retained-secret recovery implies exact point recovery. -/
theorem exact_implies_point (sample : RetainedSample g N receiverTape)
    (out : Bits (retainedWidth g N receiverTape))
    (h : out = encodeRetained g N receiverTape sample) :
    outputPoint (retainedTail g N receiverTape) out = fun i => bitToBool (sample.1 i) := by
  subst out
  exact outputPoint_encode g N receiverTape sample

section Resources
open WrapperResources
variable {s a m rt : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m) (hrt : PolynomiallyBounded rt)

include hm hrt in
/-- The entire retained serialization is polynomial in the original index;
requiring its exact output does not hide an exponential output convention. -/
theorem retainedWidth_polynomial :
    PolynomiallyBounded (fun N => retainedWidth (g N) N (rt N)) := by
  have hs : PolynomiallyBounded s := polynomiallyBounded_of_le hm
    (fun N => (evaluator_input_gate_bounds (g N)).1)
  have ha : PolynomiallyBounded a := polynomiallyBounded_of_le hm
    (fun N => by have h := (g N).program.wire_count; omega)
  exact polynomiallyBounded_add ha (polynomiallyBounded_add hs
    (polynomiallyBounded_add
      (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s a m g hm)
      (polynomiallyBounded_mul (generated_witness_polynomiallyBounded s a m g hm) hrt)))
end Resources

end NuSeal.EncodedExactRecovery
