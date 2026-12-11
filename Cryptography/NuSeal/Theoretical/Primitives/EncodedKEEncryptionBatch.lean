import Theoretical.Circuits.EncodedOracleDAGBundle
import Theoretical.Circuits.EncodedOracleDAGTrace

/-!
# Fixed-input guarded encryption batches

A batch is a concrete finite unrolling of one physical guarded oracle site per
coordinate. Every query reads only the original input wires. Its full law keeps
all responses, including designated failures, in row-major order.
-/
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.EncodedKEEncryptionBatch
open KernelExecutionCore (traceCost)
open FiniteRealLaw EncodedOracleDAG
open scoped BigOperators
variable {σ : Signature} {inputs count : Nat}

/-- Row-major flattening, with the coordinate index before the response bit. -/
def flattenResponses {count width : Nat} (responses : Fin count → Bits width) :
    Bits (count * width) := Circuit.flattenBundle responses

@[simp] theorem flattenResponses_apply {count width : Nat}
    (responses : Fin count → Bits width) (i : Fin count) (j : Fin width) :
    flattenResponses responses (finProdFinEquiv (i,j)) = responses i j := by
  simp [flattenResponses]

/-- One actual guarded call, selecting only the newly appended response wires. -/
def slot (op : σ.Op) (args : Fin (σ.inputArity op) → Fin inputs)
    (enable : Fin inputs) : Circuit σ inputs (σ.outputArity op) :=
  ⟨inputs + σ.outputArity op, .oracle (.inputs inputs) op args enable, Fin.natAdd inputs⟩

@[simp] theorem slot_eval (sem : Semantics σ) (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin inputs) (enable : Fin inputs) (x : Bits inputs) :
    (slot op args enable).eval sem x = slotLaw sem op (x ∘ args) (x enable) := by
  apply eq_of_expect_eq
  intro test
  simp only [slot, Circuit.eval, eval_oracle_slotLaw, Program.eval,
    expect_map, expect_bind, expect_pure]
  apply expect_congr
  intro response
  congr 1
  funext i
  simp

/-- Keep the initial input and unroll the fixed bundle without recomputation. -/
def batchWithInput (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs)
    (enable : Fin inputs) : Circuit σ inputs (inputs + count * σ.outputArity op) :=
  (Circuit.bundleCount (fun i => slot op (bundle i) enable)).keepInput

/-- Exact independent law conditional on the shared classical input. -/
theorem batchWithInput_eval (sem : Semantics σ) (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs)
    (enable : Fin inputs) (x : Bits inputs) :
    (batchWithInput op bundle enable).eval sem x =
      (independent (fun i => slotLaw sem op (x ∘ bundle i) (x enable))).map
        (fun responses => Fin.append x (flattenResponses responses)) := by
  simp only [batchWithInput, Circuit.eval_keepInput, Circuit.eval_bundleCount,
    slot_eval, law_map_map, flattenResponses]

@[simp] theorem batchWithInput_constants (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs) (enable : Fin inputs) :
    (batchWithInput op bundle enable).program.constants = 0 := by
  simp [batchWithInput, Circuit.keepInput, slot, Program.constants]

@[simp] theorem batchWithInput_gates (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs) (enable : Fin inputs) :
    (batchWithInput op bundle enable).program.gates = 0 := by
  simp [batchWithInput, Circuit.keepInput, slot, Program.gates]

@[simp] theorem batchWithInput_calls (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs) (enable : Fin inputs) :
    (batchWithInput op bundle enable).program.calls = count := by
  simp [batchWithInput, Circuit.keepInput, slot, Program.calls]

@[simp] theorem batchWithInput_oracleCost (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs)
    (enable : Fin inputs) (price : σ.Op → Nat) :
    (batchWithInput op bundle enable).program.oracleCost price = count * price op := by
  simp [batchWithInput, Circuit.keepInput, slot, Program.oracleCost]

private theorem oracleWires_bundle {n count width : Nat}
    (cs : Fin count → Circuit σ n width) :
    (Circuit.bundleCount cs).program.oracleWires = ∑ i, (cs i).program.oracleWires := by
  induction count with
  | zero => simp [Circuit.bundleCount, Circuit.select, Program.oracleWires]
  | succ count ih =>
      simp only [Circuit.bundleCount, Circuit.mapOutput, Circuit.fanout,
        Circuit.keepInput, Circuit.comp, Circuit.relabel, Program.oracleWires_compose,
        oracleWires_rewireProgram, ih, Fin.sum_univ_succ]

@[simp] theorem batchWithInput_oracleWires (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs) (enable : Fin inputs) :
    (batchWithInput op bundle enable).program.oracleWires = count * σ.outputArity op := by
  simp [batchWithInput, Circuit.keepInput, oracleWires_bundle, slot, Program.oracleWires]

@[simp] theorem batchWithInput_wires (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs) (enable : Fin inputs) :
    (batchWithInput op bundle enable).wires = inputs + count * σ.outputArity op := by
  have h := (batchWithInput op bundle enable).program.wire_count
  simpa using h

/-- Every actual execution, including zero-weight paths, obeys the static price. -/
theorem batchWithInput_execute_cost_le (sem : Semantics σ) (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs)
    (enable : Fin inputs) (price : σ.Op → Nat) (x : Bits inputs)
    (path : ((batchWithInput op bundle enable).execute sem x).Space) :
    traceCost (fun e : Event σ => price e.1)
      (((batchWithInput op bundle enable).execute sem x).events path) ≤ count * price op := by
  simpa only [batchWithInput_oracleCost, Circuit.execute, KernelExecutionCore.Execution.map] using
    (batchWithInput op bundle enable).program.execute_traceCost_le sem price x path

/-! Structural cost transfer through the concrete wiring combinators. -/

private theorem valid_rewire (price : σ.Op → Nat) {n w r : Nat}
    (p : Program σ n w) (f : Fin n → Fin r) (x : Bits r)
    (post : Bits w → Nat → Prop) :
    (rewireProgram p f).Valid price x post ↔ p.Valid price (x ∘ f) post := by
  induction p with
  | inputs => rfl
  | const prev b ih =>
      simpa only [rewireProgram, Circuit.Valid, Program.Valid, appendBit_rewire]
        using ih (fun a cost => post (appendBit a b) cost)
  | nand prev l r ih =>
      simpa only [rewireProgram, Circuit.Valid, Program.Valid, appendBit_rewire]
        using ih (fun a cost => post (appendBit a (!(a l && a r))) cost)
  | oracle prev op args enable ih =>
      simpa only [rewireProgram, Circuit.Valid, Program.Valid, append_rewire,
        Function.comp_apply]
        using ih (fun a cost => if a enable then
          ∀ y : Bits (σ.outputArity op), post (Fin.append a y) (cost + price op)
          else post (Fin.append a (fun _ => false)) cost)

private theorem valid_relabel (price : σ.Op → Nat) {n k r : Nat}
    (c : Circuit σ n k) (f : Fin n → Fin r) (x : Bits r)
    (post : Bits k → Nat → Prop) :
    (c.relabel f).Valid price x post ↔ c.Valid price (x ∘ f) post := by
  exact valid_rewire price c.program f x (fun a cost => post (a ∘ c.output) cost)

private theorem valid_comp (price : σ.Op → Nat) {n k r : Nat}
    (p : Circuit σ n k) (q : Circuit σ k r) (x : Bits n)
    (post : Bits r → Nat → Prop) :
    (p.comp q).Valid price x post ↔
      p.Valid price x (fun y cp => q.Valid price y (fun z cq => post z (cp+cq))) := by
  unfold Circuit.comp Circuit.Valid
  rw [Program.valid_compose]
  apply iff_of_eq
  congr 1
  funext a cp
  exact propext (valid_relabel price q p.output a (fun z cq => post z (cp+cq)))

private theorem valid_keepInput (sem : Semantics σ) (price : σ.Op → Nat) {n k : Nat}
    (c : Circuit σ n k) (x : Bits n) (post : Bits (n+k) → Nat → Prop) :
    c.keepInput.Valid price x post ↔
      c.Valid price x (fun y cost => post (Fin.append x y) cost) := by
  rw [Circuit.valid_iff sem, Circuit.valid_iff sem]
  simp only [Circuit.execute_keepInput_output]
  rfl

private theorem valid_mapOutput (price : σ.Op → Nat) {n k r : Nat}
    (c : Circuit σ n k) (f : Fin r → Fin k) (x : Bits n)
    (post : Bits r → Nat → Prop) :
    (c.mapOutput f).Valid price x post ↔
      c.Valid price x (fun y cost => post (y ∘ f) cost) := Iff.rfl

private theorem exactCost_fanout (sem : Semantics σ) (price : σ.Op → Nat)
    {n k r : Nat} (p : Circuit σ n k) (q : Circuit σ n r) (x : Bits n)
    {cp cq : Nat} (hp : p.ExactCost price x cp) (hq : q.ExactCost price x cq) :
    (p.fanout q).ExactCost price x (cp+cq) := by
  unfold Circuit.ExactCost Circuit.fanout
  rw [valid_mapOutput, valid_comp, valid_keepInput sem]
  apply Program.Valid.mono price p.program x hp
  intro a cost ha
  dsimp only
  rw [valid_keepInput sem, valid_relabel]
  have hx : (Fin.append x (fun i => a (p.output i)) ∘
      fun i : Fin n => i.castAdd k) = x := by
    funext i
    simp
  rw [hx]
  exact Program.Valid.mono price q.program x hq (fun _ actual h => by simp [ha,h])

private theorem exactCost_bundle (sem : Semantics σ) (price : σ.Op → Nat)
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
      exact exactCost_fanout sem price _ _ x (h 0)
        (ih _ (fun i => cost i.succ) (fun i => h i.succ))

/-- The exact active price holds on all paths, without any support hypothesis. -/
theorem batchWithInput_exactCost (sem : Semantics σ) (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs)
    (enable : Fin inputs) (price : σ.Op → Nat) (x : Bits inputs) :
    (batchWithInput op bundle enable).ExactCost price x
      (count * (if x enable then price op else 0)) := by
  change (Circuit.bundleCount (fun i => slot op (bundle i) enable)).ExactCost price x _
  have h := exactCost_bundle sem price (fun i => slot op (bundle i) enable) x
    (fun _ => if x enable then price op else 0) ?_
  · simpa using h
  intro i
  cases he : x enable <;>
    simp [Circuit.ExactCost, Circuit.Valid, slot, Program.Valid, he]

theorem batchWithInput_execute_cost (sem : Semantics σ) (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs)
    (enable : Fin inputs) (price : σ.Op → Nat) (x : Bits inputs)
    (path : ((batchWithInput op bundle enable).execute sem x).Space) :
    traceCost (fun e : Event σ => price e.1)
      (((batchWithInput op bundle enable).execute sem x).events path) =
        count * (if x enable then price op else 0) :=
  Circuit.ExactCost.sound sem price _ x _
    (batchWithInput_exactCost sem op bundle enable price x) path

/-- False enable suppresses every oracle event on every complete path. -/
theorem batchWithInput_execute_disabled_events (sem : Semantics σ) (op : σ.Op)
    (bundle : Fin count → Fin (σ.inputArity op) → Fin inputs)
    (enable : Fin inputs) (x : Bits inputs) (disabled : x enable = false)
    (path : ((batchWithInput op bundle enable).execute sem x).Space) :
    ((batchWithInput op bundle enable).execute sem x).events path = [] := by
  have h := batchWithInput_execute_cost sem op bundle enable (fun _ => 1) x path
  simp only [disabled, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero] at h
  have hlength : ∀ es : List (Event σ), traceCost (fun _ => 1) es = es.length := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih => simp [traceCost, List.sum_cons] at ih ⊢; omega
  rw [hlength] at h
  exact List.length_eq_zero_iff.mp h

end NuSeal.EncodedKEEncryptionBatch
