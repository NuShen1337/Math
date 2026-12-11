import Theoretical.Transfer.Encoded.EncodedOriginalSearchPublicT
import Theoretical.Source.EncodedSourceIORegenerationTest

/-! The direct-search source-iO test regenerates Comp, M and every zero-choice
outer first message from the challenge code, then runs the searcher once. -/
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedOriginalSearchRebuild
open EncodedOracleDAG FiniteRealLaw InnerMatrixScheme
open EncodedOriginalPayload hiding Bits

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)

abbrev signature := sumSignature
  (EncodedSourceIORegeneration.signature (EncodedOriginalPublicGeneration.tapeWidth g N) keyWidth)
  (EncodedOriginalSearchPublicT.signature g N keyWidth)

def witnessCircuit : Circuit (signature g N keyWidth) s
    (originalPublicWidth g N keyWidth + CompiledPublicData.length g N) :=
  EncodedSourceIORegeneration.sourceTest g N keyWidth
    ((Circuit.oracle (σ := EncodedOriginalSearchPublicT.signature g N keyWidth) ()).keepInput)

def testCircuit : Circuit (signature g N keyWidth) s 1 :=
  EncodedSourceIORegeneration.sourceTest g N keyWidth
    (EncodedOriginalSearchPublicT.circuit g N keyWidth)

variable {RT ST Response : Type*} [Fintype RT] [Nonempty RT]
  (outer : TwoMessageOT RT ST (Bits keyWidth) Response)
  (search : Bits (originalPublicWidth g N keyWidth) → FiniteRealLaw (CompiledPublicData.Witness g N))

def semantics : Semantics (signature g N keyWidth) := sumSemantics
  (EncodedSourceIORegeneration.primitiveSemantics
    (tape := EncodedOriginalPublicGeneration.tapeWidth g N) outer) (fun _ => search)

def rebuild (code : Bits s) :=
  (ConcretePublicModel.publicData g N (Generated.metadata g N) code).bind fun data =>
    (ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) => outer.first false)).bind fun keys =>
      (EncodedOriginalSearchPublicT.typedSearch g N keyWidth search ((code,data),keys)).map
        (fun w => (data,keys,w))

def encodeRebuilt (code : Bits s)
    (out : ConcretePublicModel.Data g N (Generated.Extra g N) ×
      (Fin (CompiledPublicData.length g N) → Bits keyWidth) × CompiledPublicData.Witness g N) :=
  Fin.append (encodeOriginalPublic g N keyWidth ((code,out.1),out.2.1)) out.2.2

theorem witnessCircuit_law (code : Bits s) :
    (witnessCircuit g N keyWidth).eval (semantics g N keyWidth outer search) code =
      (rebuild g N keyWidth outer search code).map (encodeRebuilt g N keyWidth code) := by
  rw [witnessCircuit, semantics, EncodedSourceIORegeneration.sourceTest_law]
  apply eq_of_expect_eq
  intro f
  simp only [Circuit.eval_keepInput, Circuit.eval_oracle, expect_bind, expect_map,
    rebuild, encodeRebuilt, EncodedOriginalSearchPublicT.typedSearch]
  rfl

theorem testCircuit_law (code : Bits s) :
    ((testCircuit g N keyWidth).eval (semantics g N keyWidth outer search) code).map (fun y => y 0) =
      sourceIOTest (rebuild g N keyWidth outer search)
        (PublicSourceReduction.test (ConcretePublicModel.verify g N)) code := by
  rw [testCircuit, semantics, EncodedSourceIORegeneration.sourceTest_law]
  simp only [law_map_bind]
  simp_rw [EncodedOriginalSearchPublicT.circuit_law]
  apply eq_of_expect_eq
  intro f
  simp only [sourceIOTest, rebuild, EncodedOriginalSearchPublicT.test,
    PublicSourceReduction.test, PublicSourceReduction.outKey, expect_bind, expect_map]

variable {outerRT outerST responseWidth : Nat}
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (searcher : EncodedOriginalSearchPublicT.Searcher g N keyWidth)

def regenerationImplementation : QuantumOracleBackend.Implementation
    (EncodedSourceIORegeneration.signature (EncodedOriginalPublicGeneration.tapeWidth g N) keyWidth)
  | .fairTape => QuantumOracleBackend.fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)
  | .receiverFirst => ot.receiverFirstQuantum

def implementation : QuantumOracleBackend.Implementation (signature g N keyWidth) :=
  QuantumOracleBackend.sumImplementation (regenerationImplementation g N keyWidth ot)
    (EncodedOriginalSearchPublicT.implementation g N keyWidth searcher)

theorem implementation_semantics (hcorrect : ot.Correct) :
    QuantumOracleBackend.semantics (implementation g N keyWidth ot searcher) =
      semantics g N keyWidth (ot.toOT hcorrect) searcher.law := by
  funext op args
  cases op with
  | inl op =>
    cases op with
    | fairTape => exact QuantumOracleBackend.fairBits_law _ args
    | receiverFirst => exact ot.receiverFirstQuantum_law hcorrect args
  | inr op => rfl

def compileTest : QuantumOracleBackend.Primitive s 1 :=
  QuantumOracleBackend.flatCompile (implementation g N keyWidth ot searcher) (testCircuit g N keyWidth)

theorem compileTest_law (hcorrect : ot.Correct) (code : Bits s) :
    ((compileTest g N keyWidth ot searcher).law code).map (fun y => y 0) =
      sourceIOTest (rebuild g N keyWidth (ot.toOT hcorrect) searcher.law)
        (PublicSourceReduction.test (ConcretePublicModel.verify g N)) code := by
  rw [compileTest, QuantumOracleBackend.flatCompile_law, implementation_semantics _ _ _ _ _ hcorrect]
  exact testCircuit_law g N keyWidth (ot.toOT hcorrect) searcher.law code

end NuSeal.EncodedOriginalSearchRebuild

#print axioms NuSeal.EncodedOriginalSearchRebuild.witnessCircuit_law
#print axioms NuSeal.EncodedOriginalSearchRebuild.testCircuit_law
#print axioms NuSeal.EncodedOriginalSearchRebuild.compileTest_law
