import Theoretical.Transfer.Encoded.EncodedOriginalSearchVerifier
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumPrograms

/-! One finite primitive returns one classical signed-word witness. The public
Boolean test is precisely that one execution followed by the original exact
relation verifier; there is no decoder or useful-key predicate in its syntax. -/
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedOriginalSearchPublicT
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)

abbrev signature := EncodedExtractionController.hSignature
  (originalPublicWidth g N keyWidth) (CompiledPublicData.length g N)

abbrev Searcher := QuantumOracleBackend.Primitive
  (originalPublicWidth g N keyWidth) (CompiledPublicData.length g N)

def typedSearch (search : Bits (originalPublicWidth g N keyWidth) →
    FiniteRealLaw (CompiledPublicData.Witness g N)) (p : OriginalPublic g N keyWidth) :=
  search (encodeOriginalPublic g N keyWidth p)

def test (search : Bits (originalPublicWidth g N keyWidth) →
    FiniteRealLaw (CompiledPublicData.Witness g N)) (p : OriginalPublic g N keyWidth) :
    FiniteRealLaw Bool := (typedSearch g N keyWidth search p).map (ConcretePublicModel.verify g N p)

def circuit : Circuit (signature g N keyWidth) (originalPublicWidth g N keyWidth) 1 :=
  (Circuit.oracle ()).keepInput.comp (Circuit.ofNand (EncodedOriginalSearchVerifier.circuit g N keyWidth))

theorem circuit_law (search : Bits (originalPublicWidth g N keyWidth) →
    FiniteRealLaw (CompiledPublicData.Witness g N)) (p : OriginalPublic g N keyWidth) :
    ((circuit g N keyWidth).eval (fun _ => search) (encodeOriginalPublic g N keyWidth p)).map
      (fun y => y 0) = test g N keyWidth search p := by
  apply eq_of_expect_eq
  intro f
  simp only [circuit, Circuit.eval_comp, Circuit.eval_keepInput, Circuit.eval_oracle,
    Circuit.eval_ofNand, expect_map, expect_bind, expect_pure, test, typedSearch]
  apply expect_congr
  intro w
  exact congrArg f (EncodedOriginalSearchVerifier.circuit_eval g N keyWidth p w)

/-- One H/search call, irrespective of the supplied descriptor or its output. -/
@[simp] theorem circuit_calls : (circuit g N keyWidth).program.calls = 1 := by
  simp [circuit, Circuit.keepInput, Circuit.ofNand]

def implementation (search : Searcher g N keyWidth) :
    QuantumOracleBackend.Implementation (signature g N keyWidth) := fun _ => search

def compile (search : Searcher g N keyWidth) :
    QuantumOracleBackend.Primitive (originalPublicWidth g N keyWidth) 1 :=
  QuantumOracleBackend.flatCompile (implementation g N keyWidth search) (circuit g N keyWidth)

theorem compile_law (search : Searcher g N keyWidth) (p : OriginalPublic g N keyWidth) :
    ((compile g N keyWidth search).law (encodeOriginalPublic g N keyWidth p)).map
      (fun y => y 0) = test g N keyWidth search.law p := by
  rw [compile, QuantumOracleBackend.flatCompile_law]
  exact circuit_law g N keyWidth search.law p

def success (search : Bits (originalPublicWidth g N keyWidth) →
    FiniteRealLaw (CompiledPublicData.Witness g N))
    (keyLaw : FiniteRealLaw (OriginalPublic g N keyWidth)) : ℝ :=
  keyLaw.kernelAcceptance (test g N keyWidth search)

/-- Equality on any entire public-key law, in particular every actual KeyGen
branch. The searcher is neither filtered nor restarted. -/
theorem allKeyGen_acceptance (search : Searcher g N keyWidth)
    (keyLaw : FiniteRealLaw (OriginalPublic g N keyWidth)) :
    (keyLaw.map (encodeOriginalPublic g N keyWidth)).kernelAcceptance
      (fun bits => ((compile g N keyWidth search).law bits).map (fun y => y 0)) =
      success g N keyWidth search.law keyLaw := by
  simp only [success, kernelAcceptance_eq, expect_map, compile_law]

end NuSeal.EncodedOriginalSearchPublicT

#print axioms NuSeal.EncodedOriginalSearchPublicT.circuit_law
#print axioms NuSeal.EncodedOriginalSearchPublicT.circuit_calls
#print axioms NuSeal.EncodedOriginalSearchPublicT.compile_law
#print axioms NuSeal.EncodedOriginalSearchPublicT.allKeyGen_acceptance
