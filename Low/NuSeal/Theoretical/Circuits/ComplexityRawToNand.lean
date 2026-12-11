import Complexitylib.Circuits.Encoding.Defs
import Theoretical.Circuits.AndOrRawToNand

/-!
# A checked Complexitylib raw-circuit to NuSeal NAND bridge

This module imports the actual upstream machine-facing definitions and the
ported NuSeal compiler in one Lean environment. The only representation change
copies the AND/OR constructor, both absolute wire references, and both negation
flags. Its commutation laws hold even for malformed circuits and empty lists.

For topologically ordered upstream circuits the total compiler returns actual
`NuSeal.NandArithmetic.Circuit` syntax, agrees with the upstream optional-array
evaluator on every source wire, and uses at most four NAND gates per raw gate.
Arbitrary output bundles and upstream's nonempty last-output convention are
included. This is a finite circuit bridge; machine unrolling, input layout,
uniformity, and a machine-time bound remain outside this module.
-/
namespace NuSeal.Exploration.ComplexityRawToNand

open NuSeal.NandArithmetic NuSeal.NandConstruction

abbrev SourceGate := Complexity.CircuitCode.RawGate
abbrev SourceCircuit := Complexity.CircuitCode.RawCircuit

/-- Copy the two operation constructors; no Boolean convention is changed. -/
def copyOp : Complexity.AndOrOp → AndOrToNand.Op
  | .and => .and
  | .or => .or

/-- Copy every computational field of an actual upstream gate. -/
def copyGate (g : SourceGate) : AndOrRawToNand.RawGate :=
  ⟨copyOp g.op, g.input₀, g.input₁, g.negated₀, g.negated₁⟩

/-- Preserve gate order and references, hence all existing sharing. -/
def copyCircuit (c : SourceCircuit) : AndOrRawToNand.RawCircuit := c.map copyGate

@[simp] theorem length_copyCircuit (c : SourceCircuit) :
    (copyCircuit c).length = c.length := by simp [copyCircuit]

@[simp] theorem copyCircuit_eq_nil (c : SourceCircuit) :
    copyCircuit c = [] ↔ c = [] := by simp [copyCircuit]

@[simp] theorem wellFormedAt_copyGate (g : SourceGate) (available : Nat) :
    (copyGate g).WellFormedAt available ↔ g.WellFormedAt available := Iff.rfl

@[simp] theorem eval_copyGate (g : SourceGate) (a b : Bool) :
    (copyGate g).eval a b = g.eval a b := by
  cases g with
  | mk op input₀ input₁ negated₀ negated₁ =>
    cases op <;> rfl

/-- Copying exactly preserves the source indexed topological predicate. -/
@[simp] theorem topologicallyWellFormed_copyCircuit (n : Nat) (c : SourceCircuit) :
    (copyCircuit c).TopologicallyWellFormed n ↔ c.TopologicallyWellFormed n := by
  constructor
  · intro h i
    have hi : i.val < (copyCircuit c).length := by
      rw [length_copyCircuit]
      exact i.isLt
    have hg := h ⟨i.val, hi⟩
    simpa [copyCircuit, List.get_eq_getElem, AndOrRawToNand.RawGate.WellFormedAt,
      Complexity.CircuitCode.RawGate.WellFormedAt, copyGate] using hg
  · intro h i
    change ((copyCircuit c).get ⟨i.val, i.isLt⟩).WellFormedAt (n + i.val)
    have hi : i.val < c.length := by
      simpa only [length_copyCircuit] using i.isLt
    have hg := h ⟨i.val, hi⟩
    simpa [copyCircuit, List.get_eq_getElem, AndOrRawToNand.RawGate.WellFormedAt,
      Complexity.CircuitCode.RawGate.WellFormedAt, copyGate] using hg

/-- The source single-output validity adds precisely nonemptiness. -/
theorem wellFormed_copyCircuit (n : Nat) (c : SourceCircuit) :
    (copyCircuit c ≠ [] ∧ (copyCircuit c).TopologicallyWellFormed n) ↔
      c.WellFormed n := by
  simp [Complexity.CircuitCode.RawCircuit.WellFormed]

/-- Exact optional-array evaluator commutation, without well-formedness assumptions. -/
theorem evalAux_copyCircuit (c : SourceCircuit) (wires : Array Bool) :
    (copyCircuit c).evalAux? wires = c.evalAux? wires := by
  induction c generalizing wires with
  | nil => rfl
  | cons g gs ih =>
    simp only [copyCircuit, List.map_cons, AndOrRawToNand.RawCircuit.evalAux?,
      Complexity.CircuitCode.RawCircuit.evalAux?]
    change (wires[g.input₀]?).bind (fun a =>
      (wires[g.input₁]?).bind (fun b =>
        (copyCircuit gs).evalAux? (wires.push ((copyGate g).eval a b)))) = _
    simp only [eval_copyGate, ih]
    rfl

/-- Exact last-output evaluator commutation, including rejection behavior. -/
theorem eval_copyCircuit (c : SourceCircuit) (input : List Bool) :
    (copyCircuit c).eval? input = c.eval? input := by
  unfold AndOrRawToNand.RawCircuit.eval? Complexity.CircuitCode.RawCircuit.eval?
  rw [evalAux_copyCircuit]
  simp [copyCircuit]

/-- The actual upstream evaluator succeeds exactly for topologically valid references. -/
theorem evalAux_isSome_iff (c : SourceCircuit) (wires : Array Bool) :
    (c.evalAux? wires).isSome ↔ c.TopologicallyWellFormed wires.size := by
  rw [← evalAux_copyCircuit, AndOrRawToNand.RawCircuit.evalAux_isSome_iff,
    AndOrRawToNand.RawCircuit.ordered_iff_topological,
    topologicallyWellFormed_copyCircuit]

/-- Total elaboration of actual upstream ordered raw circuits. -/
def toProgram (n : Nat) (c : SourceCircuit) (h : c.TopologicallyWellFormed n) :
    AndOrToNand.Program n (n + c.length) :=
  AndOrRawToNand.castWires (by simp)
    (AndOrRawToNand.toProgram n (copyCircuit c)
      ((topologicallyWellFormed_copyCircuit n c).2 h))

@[simp] theorem gates_toProgram (n : Nat) (c : SourceCircuit)
    (h : c.TopologicallyWellFormed n) : (toProgram n c h).gates = c.length := by
  simp [toProgram]

theorem eval_toProgram (n : Nat) (c : SourceCircuit)
    (h : c.TopologicallyWellFormed n) (x : Fin n → Bool) :
    c.evalAux? (Array.ofFn x) = some (AndOrRawToNand.values (toProgram n c h) x) := by
  simpa only [toProgram, AndOrRawToNand.values_castWires, evalAux_copyCircuit] using
    AndOrRawToNand.eval_toProgram n (copyCircuit c)
      ((topologicallyWellFormed_copyCircuit n c).2 h) x

/-- Real NuSeal NAND syntax returning all primary and intermediate source wires. -/
def compileAll (n : Nat) (c : SourceCircuit) (h : c.TopologicallyWellFormed n) :
    Circuit n (n + c.length) := (toProgram n c h).compile

/-- Exact agreement with the actual upstream array evaluator on every input. -/
theorem eval_compileAll (n : Nat) (c : SourceCircuit)
    (h : c.TopologicallyWellFormed n) (x : Fin n → Bool) :
    c.evalAux? (Array.ofFn x) = some (Array.ofFn ((compileAll n c h).eval x)) := by
  simpa [compileAll, AndOrRawToNand.values] using eval_toProgram n c h x

theorem gates_compileAll_le (n : Nat) (c : SourceCircuit)
    (h : c.TopologicallyWellFormed n) : (compileAll n c h).gates ≤ 4 * c.length := by
  simpa [compileAll] using (toProgram n c h).gates_compile_le

theorem wires_compileAll_le (n : Nat) (c : SourceCircuit)
    (h : c.TopologicallyWellFormed n) :
    (compileAll n c h).wires ≤ n + 4 * c.length := by
  simpa [compileAll] using (toProgram n c h).wires_compile_le

/-- Output selection can repeat, reorder, or omit any source wires. -/
def compileOutputs (n : Nat) (c : SourceCircuit) (h : c.TopologicallyWellFormed n)
    {k : Nat} (output : Fin k → Fin (n + c.length)) : Circuit n k :=
  (compileAll n c h).mapOutput output

theorem eval_compileOutputs (n : Nat) (c : SourceCircuit)
    (h : c.TopologicallyWellFormed n) {k : Nat}
    (output : Fin k → Fin (n + c.length)) (x : Fin n → Bool) (i : Fin k) :
    (c.evalAux? (Array.ofFn x)).bind (fun wires => wires[(output i).val]?) =
      some ((compileOutputs n c h output).eval x i) := by
  rw [eval_compileAll]
  change (Array.ofFn ((compileAll n c h).eval x))[(output i).val]? = _
  simp [(output i).isLt, compileOutputs]

theorem gates_compileOutputs_le (n : Nat) (c : SourceCircuit)
    (h : c.TopologicallyWellFormed n) {k : Nat}
    (output : Fin k → Fin (n + c.length)) :
    (compileOutputs n c h output).gates ≤ 4 * c.length := by
  simpa [compileOutputs] using gates_compileAll_le n c h

/-- The last raw gate is the upstream single-output convention. -/
def lastWire (n : Nat) (c : SourceCircuit) (hne : c ≠ []) : Fin (n + c.length) :=
  ⟨n + c.length - 1, by have := List.length_pos_iff.mpr hne; omega⟩

/-- A total single-output compiler accepts the actual upstream validity predicate. -/
def compileLast (n : Nat) (c : SourceCircuit) (h : c.WellFormed n) : Circuit n 1 :=
  compileOutputs n c h.2 (fun _ => lastWire n c h.1)

theorem eval_compileLast (n : Nat) (c : SourceCircuit) (h : c.WellFormed n)
    (x : Fin n → Bool) :
    c.eval? (List.ofFn x) = some ((compileLast n c h).eval x 0) := by
  simpa [Complexity.CircuitCode.RawCircuit.eval?, h.1, compileLast, lastWire] using
    eval_compileOutputs n c h.2 (fun _ : Fin 1 => lastWire n c h.1) x 0

theorem eval_compileLast_list (c : SourceCircuit) (input : List Bool)
    (h : c.WellFormed input.length) :
    c.eval? input = some ((compileLast input.length c h).eval input.get 0) := by
  simpa only [List.ofFn_get] using eval_compileLast input.length c h input.get

theorem gates_compileLast_le (n : Nat) (c : SourceCircuit) (h : c.WellFormed n) :
    (compileLast n c h).gates ≤ 4 * c.length :=
  gates_compileOutputs_le n c h.2 _

/-- A bundled end-to-end specification, with no compiler-correctness premise. -/
theorem compileLast_spec (n : Nat) (c : SourceCircuit) (h : c.WellFormed n) :
    (compileLast n c h).gates ≤ 4 * c.length ∧
      ∀ x : Fin n → Bool,
        c.eval? (List.ofFn x) = some ((compileLast n c h).eval x 0) :=
  ⟨gates_compileLast_le n c h, eval_compileLast n c h⟩

/-- Unchecked actual upstream lists are accepted exactly when references point backwards. -/
def compile? (n : Nat) (c : SourceCircuit) : Option (Σ m, Circuit n m) :=
  AndOrRawToNand.compile? n (copyCircuit c)

theorem compile?_isSome_iff (n : Nat) (c : SourceCircuit) :
    (compile? n c).isSome ↔ c.TopologicallyWellFormed n := by
  simp [compile?, AndOrRawToNand.compile?_isSome_iff]

theorem compile?_spec (n : Nat) (c : SourceCircuit) (d : Σ m, Circuit n m)
    (hd : compile? n c = some d) :
    c.TopologicallyWellFormed n ∧ d.1 = n + c.length ∧
      d.2.gates ≤ 4 * c.length ∧
      ∀ x : Fin n → Bool,
        c.evalAux? (Array.ofFn x) = some (Array.ofFn (d.2.eval x)) := by
  simpa only [topologicallyWellFormed_copyCircuit, length_copyCircuit,
    evalAux_copyCircuit] using AndOrRawToNand.compile?_spec n (copyCircuit c) d hd

#print axioms topologicallyWellFormed_copyCircuit
#print axioms wellFormed_copyCircuit
#print axioms evalAux_copyCircuit
#print axioms eval_copyCircuit
#print axioms evalAux_isSome_iff
#print axioms eval_compileAll
#print axioms gates_compileAll_le
#print axioms eval_compileOutputs
#print axioms eval_compileLast
#print axioms eval_compileLast_list
#print axioms gates_compileLast_le
#print axioms compileLast_spec
#print axioms compile?_isSome_iff
#print axioms compile?_spec

end NuSeal.Exploration.ComplexityRawToNand
