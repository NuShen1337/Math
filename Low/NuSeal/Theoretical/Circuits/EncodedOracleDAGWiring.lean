import Theoretical.Circuits.EncodedOracleDAGNand

set_option backward.isDefEq.respectTransparency false

/-! # Reconstructed wire-preserving composition of actual oracle DAGs -/
namespace NuSeal.EncodedOracleDAG
open FiniteRealLaw KernelExecutionCore

noncomputable def slotLaw {σ : Signature} (sem : Semantics σ) (op : σ.Op)
    (args : Bits (σ.inputArity op)) (enable : Bool) : FiniteRealLaw (Bits (σ.outputArity op)) :=
  if enable then sem op args else pure (fun _ => false)

theorem eval_oracle_slotLaw {σ : Signature} (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (op : σ.Op) (args : Fin (σ.inputArity op) → Fin w)
    (enable : Fin w) (x : Bits n) :
    (p.oracle op args enable).eval sem x = (p.eval sem x).bind (fun a =>
      (slotLaw sem op (a ∘ args) (a enable)).map (Fin.append a)) := by
  change (p.eval sem x).bind (fun a =>
    if a enable then (sem op (fun i => a (args i))).map (Fin.append a)
    else pure (Fin.append a (fun _ => false))) = _
  congr 1
  funext a
  cases h : a enable <;> simp [slotLaw, law_map_pure, Function.comp_def]

/-- Relabel old wires and append each actual site exactly once. -/
def rewireProgram {σ : Signature} {n w r : Nat} (p : Program σ n w)
    (f : Fin n → Fin r) : Circuit σ r w :=
  match p with
  | .inputs _ => Circuit.select f
  | .const prev b =>
    let c := rewireProgram prev f
    ⟨c.wires+1, .const c.program b,
      Fin.lastCases (Fin.last c.wires) (fun i => (c.output i).castSucc)⟩
  | .nand prev l r =>
    let c := rewireProgram prev f
    ⟨c.wires+1, .nand c.program (c.output l) (c.output r),
      Fin.lastCases (Fin.last c.wires) (fun i => (c.output i).castSucc)⟩
  | .oracle prev op args enable =>
    let c := rewireProgram prev f
    ⟨c.wires+σ.outputArity op, .oracle c.program op (c.output ∘ args) (c.output enable),
      Fin.append (fun i => (c.output i).castAdd _) (fun i => i.natAdd c.wires)⟩

theorem appendBit_rewire {a b : Nat} (xs : Bits a) (bit : Bool) (f : Fin b → Fin a) :
    (fun i => appendBit xs bit (Fin.lastCases (Fin.last a) (fun j => (f j).castSucc) i)) =
      appendBit (fun i => xs (f i)) bit := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [appendBit]

theorem append_rewire {a b k : Nat} (xs : Bits a) (ys : Bits k) (f : Fin b → Fin a) :
    (fun i => Fin.append xs ys (Fin.append (fun j => (f j).castAdd k) (fun j => j.natAdd a) i)) =
      Fin.append (fun i => xs (f i)) ys := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp []

theorem eval_rewireProgram {σ : Signature} (sem : Semantics σ) {n w r : Nat}
    (p : Program σ n w) (f : Fin n → Fin r) (x : Bits r) :
    (rewireProgram p f).eval sem x = p.eval sem (x ∘ f) := by
  induction p with
  | inputs => simp only [rewireProgram, Circuit.select, Circuit.eval, Program.eval, law_map_pure]; rfl
  | const prev b ih =>
    apply eq_of_expect_eq
    intro test
    have h := congrArg (fun μ => μ.expect (fun a => test (appendBit a b))) ih
    simpa only [rewireProgram, Circuit.eval, Program.eval, expect_map, appendBit_rewire] using h
  | nand prev l r ih =>
    apply eq_of_expect_eq
    intro test
    have h := congrArg (fun μ => μ.expect (fun a => test (appendBit a (!(a l && a r))))) ih
    simpa only [rewireProgram, Circuit.eval, Program.eval, expect_map, appendBit_rewire,
      Function.comp_apply] using h
  | oracle prev op args enable ih =>
    apply eq_of_expect_eq
    intro test
    have h := congrArg (fun μ => μ.expect (fun a =>
      (slotLaw sem op (a ∘ args) (a enable)).expect (fun b => test (Fin.append a b)))) ih
    simpa only [rewireProgram, Circuit.eval, eval_oracle_slotLaw, expect_map, expect_bind,
      append_rewire, Function.comp_def] using h

@[simp] theorem constants_rewireProgram {σ : Signature} {n w r : Nat}
    (p : Program σ n w) (f : Fin n → Fin r) :
    (rewireProgram p f).program.constants = p.constants := by
  induction p <;> simp_all [rewireProgram, Circuit.select, Program.constants]
@[simp] theorem gates_rewireProgram {σ : Signature} {n w r : Nat}
    (p : Program σ n w) (f : Fin n → Fin r) :
    (rewireProgram p f).program.gates = p.gates := by
  induction p <;> simp_all [rewireProgram, Circuit.select, Program.gates]
@[simp] theorem calls_rewireProgram {σ : Signature} {n w r : Nat}
    (p : Program σ n w) (f : Fin n → Fin r) :
    (rewireProgram p f).program.calls = p.calls := by
  induction p <;> simp_all [rewireProgram, Circuit.select, Program.calls]
@[simp] theorem oracleWires_rewireProgram {σ : Signature} {n w r : Nat}
    (p : Program σ n w) (f : Fin n → Fin r) :
    (rewireProgram p f).program.oracleWires = p.oracleWires := by
  induction p <;> simp_all [rewireProgram, Circuit.select, Program.oracleWires]

@[simp] theorem oracleCost_rewireProgram {σ : Signature} {n w r : Nat}
    (price : σ.Op → Nat) (p : Program σ n w) (f : Fin n → Fin r) :
    (rewireProgram p f).program.oracleCost price = p.oracleCost price := by
  induction p <;> simp_all [rewireProgram, Circuit.select, Program.oracleCost]

namespace Circuit
variable {σ : Signature} {n k r : Nat}

def relabel (c : Circuit σ n k) (f : Fin n → Fin r) : Circuit σ r k :=
  let d := rewireProgram c.program f
  ⟨d.wires,d.program,d.output ∘ c.output⟩

def comp (p : Circuit σ n k) (q : Circuit σ k r) : Circuit σ n r :=
  let d := q.relabel p.output
  ⟨d.wires,p.program.compose d.program,d.output⟩

def mapOutput (c : Circuit σ n k) (f : Fin r → Fin k) : Circuit σ n r :=
  ⟨c.wires,c.program,c.output ∘ f⟩

@[simp] theorem eval_relabel (sem : Semantics σ) (c : Circuit σ n k)
    (f : Fin n → Fin r) (x : Bits r) :
    (c.relabel f).eval sem x = c.eval sem (x ∘ f) := by
  apply eq_of_expect_eq
  intro test
  have h := congrArg (fun μ => μ.expect (fun a => test (a ∘ c.output)))
    (eval_rewireProgram sem c.program f x)
  simpa only [eval, relabel, expect_map, Function.comp_def] using h

@[simp] theorem eval_comp (sem : Semantics σ) (p : Circuit σ n k)
    (q : Circuit σ k r) (x : Bits n) :
    (p.comp q).eval sem x = (p.eval sem x).bind (fun y => q.eval sem y) := by
  apply eq_of_expect_eq
  intro test
  simp only [comp, eval, Program.eval_compose, expect_map, expect_bind]
  apply (p.program.eval sem x).expect_congr
  intro a
  simpa only [eval, expect_map, Function.comp_def] using
    congrArg (fun μ => μ.expect test) (eval_relabel sem q p.output a)

@[simp] theorem eval_mapOutput (sem : Semantics σ) (c : Circuit σ n k)
    (f : Fin r → Fin k) (x : Bits n) :
    (c.mapOutput f).eval sem x = (c.eval sem x).map (fun y => y ∘ f) := by
  apply eq_of_expect_eq
  intro test
  simp only [mapOutput, eval, expect_map]
  rfl

@[simp] theorem constants_relabel (c : Circuit σ n k) (f : Fin n → Fin r) :
    (c.relabel f).program.constants = c.program.constants := constants_rewireProgram c.program f
@[simp] theorem gates_relabel (c : Circuit σ n k) (f : Fin n → Fin r) :
    (c.relabel f).program.gates = c.program.gates := gates_rewireProgram c.program f
@[simp] theorem calls_relabel (c : Circuit σ n k) (f : Fin n → Fin r) :
    (c.relabel f).program.calls = c.program.calls := calls_rewireProgram c.program f
@[simp] theorem oracleWires_relabel (c : Circuit σ n k) (f : Fin n → Fin r) :
    (c.relabel f).program.oracleWires = c.program.oracleWires := oracleWires_rewireProgram c.program f

@[simp] theorem constants_comp (p : Circuit σ n k) (q : Circuit σ k r) :
    (p.comp q).program.constants = p.program.constants + q.program.constants := by
  change (p.program.compose (q.relabel p.output).program).constants = _; simp
@[simp] theorem gates_comp (p : Circuit σ n k) (q : Circuit σ k r) :
    (p.comp q).program.gates = p.program.gates + q.program.gates := by
  change (p.program.compose (q.relabel p.output).program).gates = _; simp
@[simp] theorem calls_comp (p : Circuit σ n k) (q : Circuit σ k r) :
    (p.comp q).program.calls = p.program.calls + q.program.calls := by
  change (p.program.compose (q.relabel p.output).program).calls = _; simp

@[simp] theorem oracleCost_relabel (price : σ.Op → Nat) (c : Circuit σ n k)
    (f : Fin n → Fin r) :
    (c.relabel f).program.oracleCost price = c.program.oracleCost price :=
  oracleCost_rewireProgram price c.program f

@[simp] theorem oracleCost_comp (price : σ.Op → Nat)
    (p : Circuit σ n k) (q : Circuit σ k r) :
    (p.comp q).program.oracleCost price = p.program.oracleCost price + q.program.oracleCost price := by
  change (p.program.compose (q.relabel p.output).program).oracleCost price = _
  simp

@[simp] theorem eval_select (sem : Semantics σ) (f : Fin k → Fin n) (x : Bits n) :
    (select f).eval sem x = pure (x ∘ f) := by
  simp only [select, eval, Program.eval, law_map_pure]
  rfl

/-- Retain already classical inputs; never rerun the previous circuit. -/
def keepInput (c : Circuit σ n k) : Circuit σ n (n+k) :=
  ⟨c.wires,c.program,Fin.append c.program.inputWire c.output⟩

theorem execute_keepInput_output (sem : Semantics σ) (c : Circuit σ n k)
    (x : Bits n) (s : (c.program.execute sem x).Space) :
    (c.keepInput.execute sem x).output s = Fin.append x ((c.execute sem x).output s) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [execute,keepInput,Execution.map,Function.comp_apply,Fin.append_left]
      using c.program.execute_inputWire sem x s j
  · simp only [execute,keepInput,Execution.map,Fin.append_right]

@[simp] theorem eval_keepInput (sem : Semantics σ) (c : Circuit σ n k) (x : Bits n) :
    c.keepInput.eval sem x = (c.eval sem x).map (Fin.append x) := by
  rw [← execute_outputLaw, ← execute_outputLaw sem c x]
  apply eq_of_expect_eq
  intro test
  simp only [Execution.outputLaw,expect_map]
  exact (c.program.execute sem x).law.expect_congr
    (fun s => congrArg test (execute_keepInput_output sem c x s))

/-- Two physical circuits execute once each on the same fixed classical input. -/
def fanout (p : Circuit σ n k) (q : Circuit σ n r) : Circuit σ n (k+r) :=
  (p.keepInput.comp (q.relabel (fun i => i.castAdd k)).keepInput).mapOutput
    (Fin.append (fun i : Fin k => (i.natAdd n).castAdd r) (fun i : Fin r => i.natAdd (n+k)))

@[simp] theorem eval_fanout (sem : Semantics σ) (p : Circuit σ n k)
    (q : Circuit σ n r) (x : Bits n) :
    (p.fanout q).eval sem x = (p.eval sem x).bind (fun y => (q.eval sem x).map (Fin.append y)) := by
  apply eq_of_expect_eq
  intro test
  simp only [fanout,eval_mapOutput,eval_comp,eval_keepInput,eval_relabel,expect_bind,expect_map]
  apply (p.eval sem x).expect_congr
  intro y
  have hx : (Fin.append x y ∘ fun i : Fin n => i.castAdd k) = x := by
    funext i; simp only [Function.comp_apply,Fin.append_left]
  rw [hx]
  apply (q.eval sem x).expect_congr
  intro z
  apply congrArg test
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp []

@[simp] theorem constants_fanout (p : Circuit σ n k) (q : Circuit σ n r) :
    (p.fanout q).program.constants = p.program.constants + q.program.constants := by
  simp [fanout,mapOutput,keepInput]
@[simp] theorem gates_fanout (p : Circuit σ n k) (q : Circuit σ n r) :
    (p.fanout q).program.gates = p.program.gates + q.program.gates := by
  simp [fanout,mapOutput,keepInput]
@[simp] theorem calls_fanout (p : Circuit σ n k) (q : Circuit σ n r) :
    (p.fanout q).program.calls = p.program.calls + q.program.calls := by
  simp [fanout,mapOutput,keepInput]

@[simp] theorem oracleCost_fanout (price : σ.Op → Nat)
    (p : Circuit σ n k) (q : Circuit σ n r) :
    (p.fanout q).program.oracleCost price = p.program.oracleCost price + q.program.oracleCost price := by
  simp [fanout,mapOutput,keepInput]

end Circuit
end NuSeal.EncodedOracleDAG
