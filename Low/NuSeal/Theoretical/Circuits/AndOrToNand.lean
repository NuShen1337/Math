import Theoretical.Circuits.NandArithmetic

/-!
# A finite, all-output AND/OR-to-NAND compiler

The source is the explicit acyclic datatype below, not an imported datatype from
an external complexity library. Each binary AND/OR node has two independent
input-negation flags. References always point to already-existing wires. There
are no constant nodes and no dummy inputs. The compiler preserves sharing: it
compiles the predecessor once and appends only the current node's NAND gadget.
The all-wire refinement supports arbitrary output bundles without duplicating
any source computation. This is a finite basis-conversion constituent, not a
machine-to-circuit or uniform polynomial-time compilation theorem.
-/
namespace NuSeal.Exploration.AndOrToNand
open NuSeal.NandArithmetic NuSeal.NandConstruction

inductive Op where
  | and | or
  deriving DecidableEq, Repr

def Op.eval : Op → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b

def negateIf (flag value : Bool) : Bool := if flag then !value else value

/-- A straight-line program whose new wire can only use earlier wires. -/
inductive Program : Nat → Nat → Type
  | inputs (n : Nat) : Program n n
  | step {n m : Nat} (prev : Program n m) (op : Op)
      (negLeft negRight : Bool) (left right : Fin m) : Program n (m + 1)

def Program.eval {n m : Nat} (p : Program n m) (x : Fin n → Bool) : Fin m → Bool :=
  match p with
  | .inputs _ => x
  | .step prev op nl nr left right =>
    let y := prev.eval x
    lastCasesDirect (op.eval (negateIf nl (y left)) (negateIf nr (y right))) y

def Program.gates {n m : Nat} (p : Program n m) : Nat :=
  match p with
  | .inputs _ => 0
  | .step prev _ _ _ _ _ => prev.gates + 1

/-- A possibly complemented wire, with no synthesized constants. -/
def literal (neg : Bool) : Circuit 1 1 :=
  if neg then Circuit.not else Circuit.select id

@[simp] theorem eval_literal (neg : Bool) (x : Fin 1 → Bool) (i : Fin 1) :
    (literal neg).eval x i = negateIf neg (x 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  cases neg <;> simp [literal, negateIf]

@[simp] theorem gates_literal (neg : Bool) :
    (literal neg).gates = if neg then 1 else 0 := by
  cases neg <;> simp [literal]

/-- Each selected input is either retained or inverted once. -/
def pairLiterals (nl nr : Bool) : Circuit 2 2 :=
  ((literal nl).relabel (fun _ => (0 : Fin 2))).fanout
    ((literal nr).relabel (fun _ => (1 : Fin 2)))

/-- AND uses two NAND gates after the optional inversions. OR uses De Morgan,
so an already-negated source operand needs no explicit inversion. -/
def gate (op : Op) (nl nr : Bool) : Circuit 2 1 :=
  match op with
  | .and => (pairLiterals nl nr).comp Circuit.and
  | .or => (pairLiterals (!nl) (!nr)).comp Circuit.nand

@[simp] theorem eval_gate (op : Op) (nl nr : Bool) (x : Fin 2 → Bool) (i : Fin 1) :
    (gate op nl nr).eval x i = op.eval (negateIf nl (x 0)) (negateIf nr (x 1)) := by
  cases op <;> cases nl <;> cases nr <;>
    simp [gate, pairLiterals, Op.eval, negateIf, literal, Fin.append, Fin.addCases,
      Function.comp_def]

/-- Exact node-local NAND cost; at most four. -/
def gateCost (op : Op) (nl nr : Bool) : Nat :=
  match op with
  | .and => (if nl then 1 else 0) + (if nr then 1 else 0) + 2
  | .or => (if nl then 0 else 1) + (if nr then 0 else 1) + 1

@[simp] theorem gates_gate (op : Op) (nl nr : Bool) :
    (gate op nl nr).gates = gateCost op nl nr := by
  cases op <;> cases nl <;> cases nr <;> simp [gate, gateCost, pairLiterals]

theorem gateCost_le_four (op : Op) (nl nr : Bool) : gateCost op nl nr ≤ 4 := by
  cases op <;> cases nl <;> cases nr <;> decide

/-- Select the two predecessor-wire operands without duplicating their DAGs. -/
def node {m : Nat} (op : Op) (nl nr : Bool) (left right : Fin m) : Circuit m 1 :=
  (gate op nl nr).relabel (fun i => if i = 0 then left else right)

@[simp] theorem eval_node {m : Nat} (op : Op) (nl nr : Bool) (left right : Fin m)
    (x : Fin m → Bool) (i : Fin 1) :
    (node op nl nr left right).eval x i =
      op.eval (negateIf nl (x left)) (negateIf nr (x right)) := by
  simp [node]

@[simp] theorem gates_node {m : Nat} (op : Op) (nl nr : Bool) (left right : Fin m) :
    (node op nl nr left right).gates = gateCost op nl nr := by simp [node]

/-- Compile every source wire, preserving all old wire outputs at each step.
The predecessor occurs exactly once in the recursive construction. -/
def Program.compile {n m : Nat} (p : Program n m) : Circuit n m :=
  match p with
  | .inputs _ => Circuit.select id
  | .step prev op nl nr left right =>
    prev.compile.comp ((Circuit.select id).fanout (node op nl nr left right))

private theorem append_last {m : Nat} (f : Fin m → Bool) (g : Fin 1 → Bool) :
    Fin.append f g (Fin.last m) = g 0 := by
  change Fin.append f g (Fin.natAdd m 0) = g 0
  simp

private theorem append_old {m : Nat} (f : Fin m → Bool) (g : Fin 1 → Bool) (i : Fin m) :
    Fin.append f g i.castSucc = f i := by
  change Fin.append f g (Fin.castAdd 1 i) = f i
  simp

/-- Correctness holds simultaneously for every intermediate source wire. -/
@[simp] theorem Program.eval_compile {n m : Nat} (p : Program n m) (x : Fin n → Bool) :
    p.compile.eval x = p.eval x := by
  induction p with
  | inputs => rfl
  | @step m prev op nl nr left right ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [compile, eval, ih, append_last]
    · simp [compile, eval, ih, append_old]

/-- A transparent weighted count of the actual emitted gadgets. -/
def Program.nandCost {n m : Nat} (p : Program n m) : Nat :=
  match p with
  | .inputs _ => 0
  | .step prev op nl nr _ _ => prev.nandCost + gateCost op nl nr

@[simp] theorem Program.gates_compile {n m : Nat} (p : Program n m) :
    p.compile.gates = p.nandCost := by
  induction p with
  | inputs => rfl
  | step prev op nl nr left right ih => simp [compile, nandCost, ih]

theorem Program.nandCost_le {n m : Nat} (p : Program n m) : p.nandCost ≤ 4 * p.gates := by
  induction p with
  | inputs => simp [nandCost, gates]
  | step prev op nl nr left right ih =>
    have h := gateCost_le_four op nl nr
    simp only [nandCost, gates]
    omega

theorem Program.gates_compile_le {n m : Nat} (p : Program n m) :
    p.compile.gates ≤ 4 * p.gates := by
  rw [gates_compile]
  exact p.nandCost_le

/-- The NAND graph's exact wire count includes its unchanged original input arity. -/
theorem Program.wires_compile {n m : Nat} (p : Program n m) :
    p.compile.wires = n + p.nandCost := by
  have h := p.compile.program.wire_count
  change p.compile.wires = n + p.compile.gates at h
  simpa using h

theorem Program.wires_compile_le {n m : Nat} (p : Program n m) :
    p.compile.wires ≤ n + 4 * p.gates := by
  rw [wires_compile]
  exact Nat.add_le_add_left p.nandCost_le n

/-- An arbitrary output bundle may contain inputs, intermediate wires,
reordered wires, repeated wires, or no wires. -/
structure Network (inputs outputs : Nat) where
  wires : Nat
  program : Program inputs wires
  output : Fin outputs → Fin wires

def Network.eval {n k : Nat} (p : Network n k) (x : Fin n → Bool) : Fin k → Bool :=
  p.program.eval x ∘ p.output

def Network.compile {n k : Nat} (p : Network n k) : Circuit n k :=
  p.program.compile.mapOutput p.output

@[simp] theorem Network.eval_compile {n k : Nat} (p : Network n k) (x : Fin n → Bool) :
    p.compile.eval x = p.eval x := by simp [compile, eval]

@[simp] theorem Network.gates_compile {n k : Nat} (p : Network n k) :
    p.compile.gates = p.program.nandCost := by simp [compile]

theorem Network.gates_compile_le {n k : Nat} (p : Network n k) :
    p.compile.gates ≤ 4 * p.program.gates := by
  simpa [compile] using p.program.gates_compile_le

/-- Zero inputs cannot execute even a first source gate: no constants are hidden. -/
theorem Program.no_zero_input_wires {n m : Nat} (p : Program n m) (hn : n = 0) : m = 0 := by
  induction p with
  | inputs => exact hn
  | step prev op nl nr left right ih =>
    have h := ih
    have hleft := left.isLt
    omega

theorem Program.zero_input_gates {n m : Nat} (p : Program n m) (hn : n = 0) :
    p.gates = 0 := by
  induction p with
  | inputs => rfl
  | step prev op nl nr left right ih =>
    have h := prev.no_zero_input_wires hn
    have hleft := left.isLt
    omega

/-- Two dependent source gates, with the first used twice. -/
def sharedExample : Network 2 4 :=
  let first : Program 2 3 := .step (.inputs 2) .and false false 0 1
  let second : Program 2 4 := .step first .or true false 2 2
  ⟨4, second, fun i => if i = 0 then 3 else if i = 1 then 2 else if i = 2 then 0 else 3⟩

example : sharedExample.compile.gates = 4 := by decide
example : sharedExample.compile.wires = 6 := by decide
example (x : Fin 2 → Bool) : sharedExample.compile.eval x = sharedExample.eval x :=
  sharedExample.eval_compile x

example : sharedExample.compile.eval ![true, false] = ![true, false, true, true] := by
  rw [Network.eval_compile]
  funext i
  fin_cases i <;> rfl

example : (Program.inputs 0).compile.gates = 0 := rfl
example : (Program.inputs 0).compile.wires = 0 := rfl

#eval sharedExample.compile.gates
#eval sharedExample.compile.wires
#eval List.ofFn (sharedExample.compile.eval ![true, false])

#print axioms Program.eval_compile
#print axioms Program.gates_compile_le
#print axioms Network.eval_compile
#print axioms Network.gates_compile_le

end NuSeal.Exploration.AndOrToNand
