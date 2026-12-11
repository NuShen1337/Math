import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationPublic
import Theoretical.Circuits.EncodedOracleDAGPrimitives
import Theoretical.Circuits.EncodedOracleDAGBundle
import Theoretical.Transfer.Encoded.EncodedCommonOracleEmbedding

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Actual source-iO public regeneration on runtime source bits

The only stochastic boundaries are one complete fair compiler-and-M tape and
one zero-choice receiver-first-message call at each outer-OT coordinate. One
copy of the verified public-generation NAND graph performs Comp and M KeyGen.
Neither publicData nor the complete regeneration wrapper is a primitive.
-/
noncomputable section
namespace NuSeal.EncodedSourceIORegeneration
open EncodedOracleDAG FiniteRealLaw EncodedOriginalPayload
open EncodedOriginalPublicGeneration

abbrev Bits := EncodedOracleDAG.Bits

inductive Primitive where
  | fairTape | receiverFirst
  deriving DecidableEq, Fintype

def signature (tapeWidth keyWidth : Nat) : Signature where
  Op := Primitive
  finite := inferInstance
  inputArity := fun _ => 0
  outputArity | .fairTape => tapeWidth | .receiverFirst => keyWidth

/-- A primitive's full law is the original outer OT first message at choice zero. -/
def primitiveSemantics {RT ST Response : Type*} [Fintype RT] [Nonempty RT]
    {tape keyWidth : Nat} (outer : TwoMessageOT RT ST (Bits keyWidth) Response) :
    Semantics (signature tape keyWidth)
  | .fairTape, _ => uniform (Bits tape)
  | .receiverFirst, _ => (uniform RT).map (outer.first false)

/-- Exactly one unconditional primitive site with no data-dependent host map. -/
def freshCall (tape keyWidth input : Nat) (op : Primitive) :
    Circuit (signature tape keyWidth) input ((signature tape keyWidth).outputArity op) :=
  (Circuit.oracle (σ := signature tape keyWidth) op).relabel Fin.elim0

@[simp] theorem freshCall_eval {tape keyWidth input : Nat}
    (sem : Semantics (signature tape keyWidth)) (op : Primitive) (x : Bits input) :
    (freshCall tape keyWidth input op).eval sem x = sem op Fin.elim0 := by
  simp only [freshCall, Circuit.eval_relabel, Circuit.eval_oracle]
  congr 1
  funext i
  exact Fin.elim0 i

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)

/-- Tape and independent complete outer keys, alongside the unchanged runtime code. -/
def inputs : Circuit (signature (tapeWidth g N) keyWidth) s (publicInputWidth g N keyWidth) :=
  (freshCall (tapeWidth g N) keyWidth s .fairTape).keepInput.fanout
    (Circuit.bundleCount (fun _ : Fin (CompiledPublicData.length g N) =>
      freshCall (tapeWidth g N) keyWidth s .receiverFirst))

/-- One fixed graph, independent of source challenge bits and every sampled key. -/
def circuit : Circuit (signature (tapeWidth g N) keyWidth) s (originalPublicWidth g N keyWidth) :=
  (inputs g N keyWidth).comp (Circuit.ofNand (publicCircuit g N keyWidth))

variable {RT ST Response : Type*} [Fintype RT] [Nonempty RT]
  (outer : TwoMessageOT RT ST (Bits keyWidth) Response)

theorem outer_product_law :
    independent (fun _ : Fin (CompiledPublicData.length g N) =>
      (uniform RT).map (outer.first false)) =
      ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) =>
        outer.first false) := by
  symm
  exact independent_map (fun _ : Fin (CompiledPublicData.length g N) => uniform RT)
    (fun _ => outer.first false)

/-- Independent fresh tapes at every actual first-message slot, without conditioning. -/
theorem inputs_law (code : Bits s) :
    (inputs g N keyWidth).eval (primitiveSemantics outer) code =
      (uniform (Bits (tapeWidth g N))).bind (fun tape =>
        (ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) =>
          outer.first false)).map (fun keys =>
            Fin.append (Fin.append code tape) (flattenBlocks keys))) := by
  apply eq_of_expect_eq
  intro test
  simp only [inputs, Circuit.eval_fanout, Circuit.eval_keepInput,
    Circuit.eval_bundleCount, freshCall_eval, primitiveSemantics,
    outer_product_law g N keyWidth outer, expect_bind, expect_map]
  rfl

/-- Full encoded original P law, retaining compiler tape, Mpk, and every outer key. -/
theorem circuit_law (code : Bits s) :
    (circuit g N keyWidth).eval (primitiveSemantics outer) code =
      (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N) code).bind
        (fun data =>
          (ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) =>
            outer.first false)).map (fun keys =>
              encodeOriginalPublic g N keyWidth ((code,data),keys))) := by
  apply eq_of_expect_eq
  intro test
  simp only [circuit, Circuit.eval_comp, inputs_law, expect_bind, expect_map,
    Circuit.eval_ofNand, expect_pure]
  rw [expect_comm]
  calc
    _ = (ProductHybrid.law (uniform RT)
        (fun _ : Fin (CompiledPublicData.length g N) => outer.first false)).expect
        (fun keys =>
          (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N) code).expect
            (fun data => test (encodeOriginalPublic g N keyWidth ((code,data),keys)))) := by
      apply expect_congr
      intro keys
      simpa only [expect_map] using
        congrArg (fun law => law.expect test) (publicCircuit_law g N keyWidth code keys)
    _ = _ := expect_comm _ _ _

/-- The decoder theorem is a semantic corollary, never a computation instruction. -/
theorem circuit_decoded_law (code : Bits s) :
    ((circuit g N keyWidth).eval (primitiveSemantics outer) code).map
      (decodeOriginalPublic g N keyWidth) =
      (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N) code).bind
        (fun data =>
          (ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) =>
            outer.first false)).map (fun keys => ((code,data),keys))) := by
  rw [circuit_law]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind, expect_map, decodeOriginalPublic_encode]

end NuSeal.EncodedSourceIORegeneration
