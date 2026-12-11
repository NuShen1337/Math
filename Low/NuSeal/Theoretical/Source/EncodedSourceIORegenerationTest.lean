import Theoretical.Source.EncodedSourceIORegenerationResources
import Theoretical.Source.SourceObfuscation

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Composing actual source regeneration with an actual public T circuit
The complete runtime P word flows into T. Disjoint signatures guarantee that
public regeneration cannot invoke H or any of T's other primitive boundaries.
-/
noncomputable section
namespace NuSeal.EncodedSourceIORegeneration
open EncodedOracleDAG FiniteRealLaw EncodedOriginalPayload
open EncodedOriginalPublicGeneration

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)
  {σ : Signature} {out : Nat}

/-- Public generation runs once; its actual full output is T's actual input. -/
def sourceTest (T : Circuit σ (originalPublicWidth g N keyWidth) out) :
    Circuit (sumSignature (signature (tapeWidth g N) keyWidth) σ) s out :=
  ((circuit g N keyWidth).inl σ).comp (T.inr (signature (tapeWidth g N) keyWidth))

variable {RT ST Response : Type*} [Fintype RT] [Nonempty RT]
  (outer : TwoMessageOT RT ST (Bits keyWidth) Response)

/-- Compositional full law for arbitrary T syntax, without an assumed T law. -/
theorem sourceTest_law (sem : Semantics σ)
    (T : Circuit σ (originalPublicWidth g N keyWidth) out) (code : Bits s) :
    (sourceTest g N keyWidth T).eval (sumSemantics (primitiveSemantics outer) sem) code =
      (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N) code).bind
        (fun data =>
          (ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) =>
            outer.first false)).bind (fun keys =>
              T.eval sem (encodeOriginalPublic g N keyWidth ((code,data),keys)))) := by
  rw [sourceTest, Circuit.eval_comp]
  simp only [Circuit.eval_inl, Circuit.eval_inr, leftSemantics_sum, rightSemantics_sum,
    circuit_law, FiniteRealLaw.bind_assoc, FiniteRealLaw.bind_map]

/-- Any separately proved original-public T law plugs directly into this controller. -/
theorem sourceTest_refines (sem : Semantics σ)
    (T : Circuit σ (originalPublicWidth g N keyWidth) 1)
    (test : Test (OriginalPublic g N keyWidth))
    (hT : ∀ p, (T.eval sem (encodeOriginalPublic g N keyWidth p)).map (fun y => y 0) = test p)
    (code : Bits s) :
    ((sourceTest g N keyWidth T).eval (sumSemantics (primitiveSemantics outer) sem) code).map
      (fun y => y 0) =
      (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N) code).bind
        (fun data =>
          (ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) =>
            outer.first false)).bind (fun keys => test ((code,data),keys))) := by
  rw [sourceTest_law]
  simp only [law_map_bind, hT]

/-- Output only the final Boolean after the complete public regeneration experiment. -/
def rebuiltBoolean (sem : Semantics σ)
    (T : Circuit σ (originalPublicWidth g N keyWidth) 1) (code : Bits s) : FiniteRealLaw Bool :=
  (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N) code).bind
    (fun data =>
      (ProductHybrid.law (uniform RT) (fun _ : Fin (CompiledPublicData.length g N) =>
        outer.first false)).bind (fun keys =>
          (T.eval sem (encodeOriginalPublic g N keyWidth ((code,data),keys))).map (fun y => y 0)))

/-- Literal sourceIOTest equality, with every public-regeneration and T outcome retained. -/
theorem sourceTest_sourceIOTest (sem : Semantics σ)
    (T : Circuit σ (originalPublicWidth g N keyWidth) 1) :
    (fun code => ((sourceTest g N keyWidth T).eval
      (sumSemantics (primitiveSemantics outer) sem) code).map (fun y => y 0)) =
      sourceIOTest (rebuiltBoolean g N keyWidth outer sem T) Prod.snd := by
  funext code
  rw [sourceTest_law]
  simp only [sourceIOTest, rebuiltBoolean, law_map_bind, map_map, Function.comp_def]

@[simp] theorem sourceTest_constants
    (T : Circuit σ (originalPublicWidth g N keyWidth) out) :
    (sourceTest g N keyWidth T).program.constants =
      (1+CompiledPublicData.length g N)+T.program.constants := by
  simp only [sourceTest, Circuit.constants_comp, Circuit.constants_inl,
    Circuit.constants_inr, circuit_constants]

@[simp] theorem sourceTest_gates
    (T : Circuit σ (originalPublicWidth g N keyWidth) out) :
    (sourceTest g N keyWidth T).program.gates = (publicCircuit g N keyWidth).gates+T.program.gates := by
  simp only [sourceTest, Circuit.gates_comp, Circuit.gates_inl, Circuit.gates_inr, circuit_gates]

@[simp] theorem sourceTest_calls
    (T : Circuit σ (originalPublicWidth g N keyWidth) out) :
    (sourceTest g N keyWidth T).program.calls = (1+CompiledPublicData.length g N)+T.program.calls := by
  simp only [sourceTest, Circuit.calls_comp, Circuit.calls_inl, Circuit.calls_inr, circuit_calls]

@[simp] theorem sourceTest_oracleCost
    (price : (sumSignature (signature (tapeWidth g N) keyWidth) σ).Op → Nat)
    (T : Circuit σ (originalPublicWidth g N keyWidth) out) :
    (sourceTest g N keyWidth T).program.oracleCost price =
      (price (.inl .fairTape)+CompiledPublicData.length g N*price (.inl .receiverFirst))+
        T.program.oracleCost (price ∘ Sum.inr) := by
  simp only [sourceTest, Circuit.oracleCost_comp, Circuit.oracleCost_inl,
    Circuit.oracleCost_inr, circuit_oracleCost, Function.comp_apply]

private theorem outputArity_cost {τ : Signature} {n w : Nat} (p : Program τ n w) :
    p.oracleWires = p.oracleCost τ.outputArity := by
  induction p <;> simp_all [Program.oracleWires, Program.oracleCost]

theorem sourceTest_oracleWires
    (T : Circuit σ (originalPublicWidth g N keyWidth) out) :
    (sourceTest g N keyWidth T).program.oracleWires =
      (tapeWidth g N+CompiledPublicData.length g N*keyWidth)+T.program.oracleWires := by
  rw [outputArity_cost, sourceTest_oracleCost, outputArity_cost]
  rfl

attribute [local irreducible] circuit inputs publicCircuit sourceTest

theorem sourceTest_wires
    (T : Circuit σ (originalPublicWidth g N keyWidth) out) :
    (sourceTest g N keyWidth T).wires =
      s+((1+CompiledPublicData.length g N)+T.program.constants)+
        ((publicCircuit g N keyWidth).gates+T.program.gates)+
        ((tapeWidth g N+CompiledPublicData.length g N*keyWidth)+T.program.oracleWires) := by
  have h := (sourceTest g N keyWidth T).program.wire_count
  rw [sourceTest_constants, sourceTest_gates, sourceTest_oracleWires] at h
  exact h

/-- Resource assertions compose from the actual T graph and the derived generation graph. -/
theorem sourceTest_exactCost
    (sem : Semantics (sumSignature (signature (tapeWidth g N) keyWidth) σ))
    (price : (sumSignature (signature (tapeWidth g N) keyWidth) σ).Op → Nat)
    (T : Circuit σ (originalPublicWidth g N keyWidth) out) (cost : Nat)
    (hT : ∀ p, T.ExactCost (price ∘ Sum.inr) p cost) (code : Bits s) :
    (sourceTest g N keyWidth T).ExactCost price code
      ((price (.inl .fairTape)+CompiledPublicData.length g N*price (.inl .receiverFirst))+cost) := by
  unfold sourceTest
  apply Circuit.exactCost_comp price
    ((circuit g N keyWidth).inl σ) (T.inr (signature (tapeWidth g N) keyWidth)) code
    (price (.inl .fairTape)+CompiledPublicData.length g N*price (.inl .receiverFirst)) cost
  · unfold Circuit.ExactCost
    rw [Circuit.valid_inl]
    exact circuit_exactCost g N keyWidth (leftSemantics sem) (price ∘ Sum.inl) code
  · intro p
    unfold Circuit.ExactCost
    rw [Circuit.valid_inr]
    exact hT p

end NuSeal.EncodedSourceIORegeneration
