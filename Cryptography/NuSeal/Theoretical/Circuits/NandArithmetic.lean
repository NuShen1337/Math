import Theoretical.Circuits.NandConstruction

/-!
# Explicit NAND DAG arithmetic

A circuit contains only finite NAND syntax and output-wire indices. Refinement
and resource bounds are theorems, never fields. Composition rewires an existing
DAG and appends each gate once; shared intermediate values are not expanded into
Boolean formulas.
-/
namespace NuSeal.NandArithmetic
open Compiler

structure Circuit (inputs outputs : Nat) where
  wires : Nat
  program : NandProgram inputs wires
  output : Fin outputs → Fin wires

def Circuit.eval {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) : Fin k → Bool :=
  fun i => c.program.eval x (c.output i)

def Circuit.gates {n k : Nat} (c : Circuit n k) : Nat := c.program.gates

def Circuit.select {n k : Nat} (f : Fin k → Fin n) : Circuit n k :=
  ⟨n, .inputs n, f⟩

@[simp] theorem Circuit.eval_select {n k : Nat} (f : Fin k → Fin n)
    (x : Fin n → Bool) : (select f).eval x = x ∘ f := rfl

@[simp] theorem Circuit.gates_select {n k : Nat} (f : Fin k → Fin n) :
    (select f).gates = 0 := rfl

/-- Replacing input labels retains each original gate exactly once. -/
def rewireProgram {n m k : Nat} (p : NandProgram n m) (f : Fin n → Fin k) : Circuit k m :=
  match p with
  | .inputs _ => Circuit.select f
  | .step prev left right =>
    let c := rewireProgram prev f
    ⟨c.wires + 1, .step c.program (c.output left) (c.output right),
      NandConstruction.lastCasesDirect (Fin.last c.wires) (fun i => (c.output i).castSucc)⟩

theorem eval_rewireProgram {n m k : Nat} (p : NandProgram n m)
    (f : Fin n → Fin k) (x : Fin k → Bool) :
    (rewireProgram p f).eval x = p.eval (x ∘ f) := by
  induction p with
  | inputs => rfl
  | @step m prev left right ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [rewireProgram, Circuit.eval, NandProgram.eval] using
        congrArg (fun a : Fin m → Bool => !(a left && a right)) ih
    · simpa [rewireProgram, Circuit.eval, NandProgram.eval] using congrFun ih j

theorem gates_rewireProgram {n m k : Nat} (p : NandProgram n m)
    (f : Fin n → Fin k) : (rewireProgram p f).gates = p.gates := by
  induction p with
  | inputs => rfl
  | step prev left right ih => simpa [rewireProgram, Circuit.gates, NandProgram.gates] using congrArg Nat.succ ih

/-- Change only the input indices, without adding or duplicating gates. -/
def Circuit.relabel {n k r : Nat} (c : Circuit n k) (f : Fin n → Fin r) : Circuit r k :=
  let b := rewireProgram c.program f
  ⟨b.wires, b.program, b.output ∘ c.output⟩

@[simp] theorem Circuit.eval_relabel {n k r : Nat} (c : Circuit n k)
    (f : Fin n → Fin r) (x : Fin r → Bool) :
    (c.relabel f).eval x = c.eval (x ∘ f) := by
  funext i
  exact congrFun (eval_rewireProgram c.program f x) (c.output i)

@[simp] theorem Circuit.gates_relabel {n k r : Nat} (c : Circuit n k)
    (f : Fin n → Fin r) : (c.relabel f).gates = c.gates :=
  gates_rewireProgram c.program f

/-- Sequential DAG composition, with shared wires preserved. -/
def Circuit.comp {n k r : Nat} (p : Circuit n k) (q : Circuit k r) : Circuit n r :=
  let b := q.relabel p.output
  ⟨b.wires, p.program.compose b.program, b.output⟩

@[simp] theorem Circuit.eval_comp {n k r : Nat} (p : Circuit n k) (q : Circuit k r)
    (x : Fin n → Bool) : (p.comp q).eval x = q.eval (p.eval x) := by
  funext i
  simp only [comp, eval, NandProgram.eval_compose]
  exact congrFun (q.eval_relabel p.output (p.program.eval x)) i

@[simp] theorem Circuit.gates_comp {n k r : Nat} (p : Circuit n k) (q : Circuit k r) :
    (p.comp q).gates = p.gates + q.gates := by
  change (p.program.compose (q.relabel p.output).program).gates = _
  rw [NandProgram.gates_compose]
  exact congrArg (p.gates + ·) (q.gates_relabel p.output)

/-- Run two circuits on the same input, returning both bundles. -/
def Circuit.fanout {n k r : Nat} (p : Circuit n k) (q : Circuit n r) : Circuit n (k + r) :=
  let b := q.relabel p.program.inputWire
  ⟨b.wires, p.program.compose b.program,
    Fin.append (fun i => b.program.inputWire (p.output i)) b.output⟩

@[simp] theorem Circuit.eval_fanout {n k r : Nat} (p : Circuit n k) (q : Circuit n r)
    (x : Fin n → Bool) : (p.fanout q).eval x = Fin.append (p.eval x) (q.eval x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [fanout, eval, Fin.append, NandProgram.eval_compose, NandProgram.eval_inputWire]
  · simp only [fanout, eval, Fin.append_right, NandProgram.eval_compose]
    change (q.relabel p.program.inputWire).eval (p.program.eval x) j = q.eval x j
    rw [eval_relabel]
    have h : p.program.eval x ∘ p.program.inputWire = x := by
      funext a
      exact p.program.eval_inputWire x a
    rw [h]

@[simp] theorem Circuit.gates_fanout {n k r : Nat} (p : Circuit n k) (q : Circuit n r) :
    (p.fanout q).gates = p.gates + q.gates := by
  change (p.program.compose (q.relabel p.program.inputWire).program).gates = _
  rw [NandProgram.gates_compose]
  exact congrArg (p.gates + ·) (q.gates_relabel p.program.inputWire)

/-- A single explicit NAND gate. -/
def Circuit.nand : Circuit 2 1 :=
  ⟨3, .step (.inputs 2) 0 1, fun _ => Fin.last 2⟩

@[simp] theorem Circuit.eval_nand (x : Fin 2 → Bool) (i : Fin 1) :
    nand.eval x i = !(x 0 && x 1) := by
  change Fin.lastCases (motive := fun _ => Bool) (!(x 0 && x 1)) x (Fin.last 2) = _
  rw [Fin.lastCases_last]

@[simp] theorem Circuit.gates_nand : nand.gates = 1 := rfl

/-- A NAND with both inputs connected to one wire. -/
def Circuit.not : Circuit 1 1 := nand.relabel (fun _ => 0)

@[simp] theorem Circuit.eval_not (x : Fin 1 → Bool) (i : Fin 1) :
    not.eval x i = !(x 0) := by simp [not]

@[simp] theorem Circuit.gates_not : not.gates = 1 := by simp [not]

def Circuit.and : Circuit 2 1 := nand.comp not

@[simp] theorem Circuit.eval_and (x : Fin 2 → Bool) (i : Fin 1) :
    and.eval x i = (x 0 && x 1) := by simp [and]

@[simp] theorem Circuit.gates_and : and.gates = 2 := by simp [and]

def Circuit.or : Circuit 2 1 :=
  ((not.relabel (fun _ => (0 : Fin 2))).fanout
    (not.relabel (fun _ => (1 : Fin 2)))).comp nand

@[simp] theorem Circuit.eval_or (x : Fin 2 → Bool) (i : Fin 1) :
    or.eval x i = (x 0 || x 1) := by
  simp [or, Fin.append, Fin.addCases]

@[simp] theorem Circuit.gates_or : or.gates = 3 := by simp [or]

/-- Output projection changes no NAND gates. -/
def Circuit.mapOutput {n k r : Nat} (p : Circuit n k) (f : Fin r → Fin k) : Circuit n r :=
  ⟨p.wires, p.program, p.output ∘ f⟩

@[simp] theorem Circuit.eval_mapOutput {n k r : Nat} (p : Circuit n k)
    (f : Fin r → Fin k) (x : Fin n → Bool) :
    (p.mapOutput f).eval x = p.eval x ∘ f := rfl

@[simp] theorem Circuit.gates_mapOutput {n k r : Nat} (p : Circuit n k)
    (f : Fin r → Fin k) : (p.mapOutput f).gates = p.gates := rfl

/-- The standard four-gate XOR, retaining its shared first NAND. -/
def Circuit.xor : Circuit 2 1 :=
  ((select id).fanout nand).comp
    (((nand.relabel (fun i => if i = 0 then 0 else 2)).fanout
      (nand.relabel (fun i => if i = 0 then 1 else 2))).comp nand)

@[simp] theorem Circuit.eval_xor (x : Fin 2 → Bool) (i : Fin 1) :
    xor.eval x i = (x 0 ^^ x 1) := by
  simp [xor, Fin.append, Fin.addCases, Function.comp_def]
  change (x 0 && (!x 0 || !x 1) || x 1 && (!x 0 || !x 1)) = _
  cases x 0 <;> cases x 1 <;> rfl

@[simp] theorem Circuit.gates_xor : xor.gates = 4 := by simp [xor]

/-- Input order is selector, true branch, false branch. -/
def Circuit.mux : Circuit 3 1 :=
  ((and.relabel (fun i => if i = 0 then 0 else 1)).fanout
    (((not.relabel (fun _ => (0 : Fin 3))).fanout (select (fun _ : Fin 1 => 2))).comp and)).comp or

@[simp] theorem Circuit.eval_mux (x : Fin 3 → Bool) (i : Fin 1) :
    mux.eval x i = (if x 0 then x 1 else x 2) := by
  simp [mux, Fin.append, Fin.addCases, Function.comp_def]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

@[simp] theorem Circuit.gates_mux : mux.gates = 8 := by simp [mux]

/-- A fixed full-adder DAG. Inputs are left, right, carry; outputs sum, carry. -/
def Circuit.fullAdder : Circuit 3 2 :=
  let first := (xor.relabel (fun i => if i = 0 then 0 else 1)).fanout (select (fun _ : Fin 1 => 2))
  (first.comp xor).fanout
    ((and.relabel (fun i => if i = 0 then 0 else 1)).fanout (first.comp and) |>.comp or)

@[simp] theorem Circuit.eval_fullAdder (x : Fin 3 → Bool) :
    fullAdder.eval x = Fin.cases (x 0 ^^ x 1 ^^ x 2)
      (fun _ => (x 0 && x 1) || ((x 0 ^^ x 1) && x 2)) := by
  funext i
  fin_cases i <;> simp [fullAdder, Fin.append, Fin.addCases, Function.comp_def, Fin.cases]
  rfl

@[simp] theorem Circuit.gates_fullAdder : fullAdder.gates = 19 := by simp [fullAdder]

def bitValue (b : Bool) : Nat := if b then 1 else 0

theorem fullAdder_value (a b c : Bool) :
    bitValue (a ^^ b ^^ c) + 2 * bitValue ((a && b) || ((a ^^ b) && c)) =
      bitValue a + bitValue b + bitValue c := by
  cases a <;> cases b <;> cases c <;> decide

end NuSeal.NandArithmetic
