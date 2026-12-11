import Theoretical.Source.EncodedSourceIORegeneration
import Theoretical.Circuits.EncodedOracleDAGWiringTrace

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Derived syntax and every-path costs for original public regeneration
No resource certificate for the whole wrapper is accepted as a parameter.
-/
noncomputable section
namespace NuSeal.EncodedSourceIORegeneration
open EncodedOracleDAG FiniteRealLaw KernelExecutionCore
open EncodedOriginalPayload EncodedOriginalPublicGeneration
open WrapperResources NandMachineFamilyResources
open scoped BigOperators

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)

@[simp] theorem circuit_constants :
    (circuit g N keyWidth).program.constants = 1+CompiledPublicData.length g N := by
  simp [circuit, inputs, freshCall, Circuit.keepInput, Circuit.ofNand]

@[simp] theorem circuit_gates :
    (circuit g N keyWidth).program.gates = (publicCircuit g N keyWidth).gates := by
  simp [circuit, inputs, freshCall, Circuit.keepInput, Circuit.ofNand, NandArithmetic.Circuit.gates]

@[simp] theorem circuit_calls :
    (circuit g N keyWidth).program.calls = 1+CompiledPublicData.length g N := by
  simp [circuit, inputs, freshCall, Circuit.keepInput, Circuit.ofNand]

@[simp] theorem circuit_oracleCost (price : Primitive → Nat) :
    (circuit g N keyWidth).program.oracleCost price =
      price .fairTape+CompiledPublicData.length g N*price .receiverFirst := by
  simp [circuit, inputs, freshCall, Circuit.keepInput, Circuit.ofNand]

private theorem oracleWires_eq_cost {σ : Signature} {n w : Nat} (p : Program σ n w) :
    p.oracleWires = p.oracleCost σ.outputArity := by
  induction p <;> simp_all [Program.oracleWires, Program.oracleCost]

theorem circuit_oracleWires :
    (circuit g N keyWidth).program.oracleWires = tapeWidth g N+CompiledPublicData.length g N*keyWidth := by
  rw [oracleWires_eq_cost, circuit_oracleCost]
  rfl

attribute [local irreducible] circuit inputs publicCircuit

theorem circuit_wires :
    (circuit g N keyWidth).wires = s+(1+CompiledPublicData.length g N)+
      (publicCircuit g N keyWidth).gates+(tapeWidth g N+CompiledPublicData.length g N*keyWidth) := by
  have h := (circuit g N keyWidth).program.wire_count
  rw [circuit_constants, circuit_gates, circuit_oracleWires] at h
  exact h

theorem fairTape_iid : uniform (Bits (tapeWidth g N)) = (uniform Bool).iid (tapeWidth g N) :=
  uniform_pi

private theorem exact_fanout {σ : Signature} (sem : Semantics σ) (price : σ.Op → Nat)
    {n k r : Nat} (p : Circuit σ n k) (q : Circuit σ n r) (x : Bits n)
    {cp cq : Nat} (hp : p.ExactCost price x cp) (hq : q.ExactCost price x cq) :
    (p.fanout q).ExactCost price x (cp+cq) := by
  apply (Circuit.valid_fanout sem price p q x _).mpr
  apply Program.Valid.mono price p.program x hp
  intro y c hc
  apply Program.Valid.mono price q.program x hq
  intro z d hd
  exact congrArg₂ (·+·) hc hd

private theorem exact_bundle {σ : Signature} (sem : Semantics σ) (price : σ.Op → Nat)
    {n count width : Nat} (cs : Fin count → Circuit σ n width) (x : Bits n)
    (cost : Fin count → Nat) (h : ∀ i, (cs i).ExactCost price x (cost i)) :
    (Circuit.bundleCount cs).ExactCost price x (∑ i, cost i) := by
  induction count with
  | zero => simp [Circuit.bundleCount, Circuit.ExactCost, Circuit.Valid,
      Circuit.select, Program.Valid]
  | succ count ih =>
      change ((cs 0).fanout (Circuit.bundleCount (fun i : Fin count => cs i.succ))).ExactCost
        price x (∑ i, cost i)
      rw [Fin.sum_univ_succ]
      exact exact_fanout sem price _ _ x (h 0)
        (ih _ (fun i => cost i.succ) (fun i => h i.succ))

private theorem exact_nand {σ : Signature} (sem : Semantics σ) (price : σ.Op → Nat)
    {n k : Nat} (c : NandArithmetic.Circuit n k) (x : Bits n) :
    (Circuit.ofNand c).ExactCost price x 0 := by
  apply (Circuit.valid_iff sem price _ x _).mpr
  intro path
  rw [Circuit.execute_ofNand_events]
  rfl

private theorem exact_freshCall {tape keyWidth input : Nat}
    (price : Primitive → Nat) (op : Primitive) (x : Bits input) :
    (freshCall tape keyWidth input op).ExactCost price x (price op) := by
  unfold freshCall Circuit.ExactCost
  rw [Circuit.valid_relabel]
  exact Circuit.exactCost_oracle (σ := signature tape keyWidth) price op _

/-- Every declared primitive actually executes, including zero-weight complete paths. -/
theorem circuit_exactCost (sem : Semantics (signature (tapeWidth g N) keyWidth))
    (price : Primitive → Nat) (code : Bits s) :
    (circuit g N keyWidth).ExactCost price code
      (price .fairTape+CompiledPublicData.length g N*price .receiverFirst) := by
  have hp : (inputs g N keyWidth).ExactCost price code
      (price .fairTape+CompiledPublicData.length g N*price .receiverFirst) := by
    unfold inputs
    apply exact_fanout sem price
    · rw [Circuit.exactCost_keepInput]
      exact exact_freshCall price .fairTape code
    · simpa using exact_bundle sem price
        (fun _ : Fin (CompiledPublicData.length g N) =>
          freshCall (tapeWidth g N) keyWidth s .receiverFirst) code
        (fun _ => price .receiverFirst) (fun _ => exact_freshCall price .receiverFirst code)
  unfold circuit
  simpa only [Nat.add_zero] using Circuit.exactCost_comp price
    (inputs g N keyWidth) (Circuit.ofNand (publicCircuit g N keyWidth)) code _ 0 hp
    (fun _ => exact_nand sem price _ _)

/-- In particular, fair-tape price 1 / first-message price 0 proves one tape call;
price 0 / price 1 proves exactly Lw genuine zero-choice first-message calls. -/
theorem circuit_traceCost (sem : Semantics (signature (tapeWidth g N) keyWidth))
    (price : Primitive → Nat) (code : Bits s)
    (path : ((circuit g N keyWidth).execute sem code).Space) :
    traceCost (fun e => price e.1) (((circuit g N keyWidth).execute sem code).events path) =
      price .fairTape+CompiledPublicData.length g N*price .receiverFirst :=
  Circuit.ExactCost.sound sem price _ code _ (circuit_exactCost g N keyWidth sem price code) path

def tapeCallPrice : Primitive → Nat | .fairTape => 1 | .receiverFirst => 0
def firstCallPrice : Primitive → Nat | .fairTape => 0 | .receiverFirst => 1

theorem circuit_one_tape_call (sem : Semantics (signature (tapeWidth g N) keyWidth))
    (code : Bits s) (path : ((circuit g N keyWidth).execute sem code).Space) :
    traceCost (fun e => tapeCallPrice e.1) (((circuit g N keyWidth).execute sem code).events path) = 1 := by
  simpa [tapeCallPrice] using circuit_traceCost g N keyWidth sem tapeCallPrice code path

theorem circuit_outer_first_calls (sem : Semantics (signature (tapeWidth g N) keyWidth))
    (code : Bits s) (path : ((circuit g N keyWidth).execute sem code).Space) :
    traceCost (fun e => firstCallPrice e.1) (((circuit g N keyWidth).execute sem code).events path) =
      CompiledPublicData.length g N := by
  simpa [firstCallPrice] using circuit_traceCost g N keyWidth sem firstCallPrice code path

section Family
variable (s a m keyWidth : Nat → Nat) (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)

include hm in
theorem calls_polynomiallyBounded :
    PolynomiallyBounded (fun N => (circuit (g N) N (keyWidth N)).program.calls) := by
  simp only [circuit_calls]
  exact polynomiallyBounded_add (polynomiallyBounded_const 1)
    (generated_witness_polynomiallyBounded s a m g hm)

include hm in
theorem constants_polynomiallyBounded :
    PolynomiallyBounded (fun N => (circuit (g N) N (keyWidth N)).program.constants) := by
  simpa only [circuit_constants, circuit_calls] using calls_polynomiallyBounded s a m keyWidth g hm

include hm in
theorem gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (circuit (g N) N (keyWidth N)).program.gates) := by
  simpa only [circuit_gates, publicCircuit_gates] using
    EncodedOriginalPublicGeneration.gates_polynomiallyBounded s a m g hm

include hm hkey in
theorem oracleWires_polynomiallyBounded :
    PolynomiallyBounded (fun N => (circuit (g N) N (keyWidth N)).program.oracleWires) := by
  simp only [circuit_oracleWires]
  exact polynomiallyBounded_add (tape_polynomiallyBounded s a m g hm)
    (polynomiallyBounded_mul (generated_witness_polynomiallyBounded s a m g hm) hkey)

include hm hkey in
theorem wires_polynomiallyBounded :
    PolynomiallyBounded (fun N => (circuit (g N) N (keyWidth N)).wires) := by
  have hs := polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  have hc := constants_polynomiallyBounded s a m keyWidth g hm
  have hg := gates_polynomiallyBounded s a m keyWidth g hm
  have ho := oracleWires_polynomiallyBounded s a m keyWidth g hm hkey
  simp only [circuit_constants] at hc
  simp only [circuit_gates] at hg
  simp only [circuit_oracleWires] at ho
  simpa only [circuit_wires] using
    polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hs hc) hg) ho

include hm in
/-- Only prices of the genuine two primitive boundaries remain as backend premises. -/
theorem oracleCost_polynomiallyBounded (price : Nat → Primitive → Nat)
    (htape : PolynomiallyBounded (fun N => price N .fairTape))
    (hfirst : PolynomiallyBounded (fun N => price N .receiverFirst)) :
    PolynomiallyBounded (fun N => (circuit (g N) N (keyWidth N)).program.oracleCost (price N)) := by
  simp only [circuit_oracleCost]
  exact polynomiallyBounded_add htape
    (polynomiallyBounded_mul (generated_witness_polynomiallyBounded s a m g hm) hfirst)
end Family
end NuSeal.EncodedSourceIORegeneration
