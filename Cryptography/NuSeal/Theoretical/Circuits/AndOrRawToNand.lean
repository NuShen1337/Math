import Theoretical.Circuits.AndOrToNand

/-!
# A checked raw-list front end for the finite AND/OR compiler

This is a Lean 4.35 compatibility port of our independent raw gate schema with
absolute natural-number references and XOR input-negation flags. It mirrors the
schema and iterative optional-array evaluator in Complexitylib's
`Circuits/Encoding/Defs.lean`, but does not import that library or claim a checked
cross-library bridge on its own. The actual field-copy correspondence is
proved separately in `ComplexityRawToNand.lean` in this common-version bridge.

The parser validates every reference, elaborates a typed acyclic program, and
preserves gate order and sharing. Topological well-formedness is sufficient for
parser success; success is proved, not an assumed compiler-correctness field.
The resulting real NAND circuit is correct for all wires and costs at most four
NAND gates per raw gate. Empty raw lists are valid all-wire identity programs,
but the single-last-output evaluator intentionally rejects them.
-/
namespace NuSeal.Exploration.AndOrRawToNand
open NuSeal.NandArithmetic NuSeal.NandConstruction AndOrToNand

structure RawGate where
  op : Op
  input₀ : Nat
  input₁ : Nat
  negated₀ : Bool
  negated₁ : Bool
  deriving DecidableEq, Repr

abbrev RawCircuit := List RawGate

def RawGate.WellFormedAt (g : RawGate) (available : Nat) : Prop :=
  g.input₀ < available ∧ g.input₁ < available

instance (g : RawGate) (available : Nat) : Decidable (g.WellFormedAt available) :=
  inferInstanceAs (Decidable (g.input₀ < available ∧ g.input₁ < available))

def RawGate.eval (g : RawGate) (value₀ value₁ : Bool) : Bool :=
  g.op.eval (g.negated₀.xor value₀) (g.negated₁.xor value₁)

@[simp] theorem xor_eq_negateIf (flag value : Bool) :
    flag.xor value = negateIf flag value := by
  cases flag <;> cases value <;> rfl

def RawCircuit.TopologicallyWellFormed (n : Nat) (c : RawCircuit) : Prop :=
  ∀ i : Fin c.length, (c.get i).WellFormedAt (n + i.val)

/-- The sequential formulation is equivalent to the indexed source condition. -/
def RawCircuit.Ordered : Nat → RawCircuit → Prop
  | _, [] => True
  | n, g :: gs => g.WellFormedAt n ∧ Ordered (n + 1) gs

@[simp] theorem RawCircuit.topologicallyWellFormed_nil (n : Nat) :
    TopologicallyWellFormed n [] := by
  intro i
  exact Fin.elim0 i

@[simp] theorem RawCircuit.topologicallyWellFormed_cons (n : Nat) (g : RawGate)
    (gs : RawCircuit) :
    TopologicallyWellFormed n (g :: gs) ↔
      g.WellFormedAt n ∧ TopologicallyWellFormed (n + 1) gs := by
  constructor
  · intro h
    constructor
    · simpa using h ⟨0, by simp⟩
    · intro i
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h i.succ
  · rintro ⟨hg, hs⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hg
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs j

theorem RawCircuit.ordered_iff_topological (n : Nat) (c : RawCircuit) :
    c.Ordered n ↔ c.TopologicallyWellFormed n := by
  induction c generalizing n with
  | nil => simp [Ordered]
  | cons g gs ih => simp [Ordered, ih]

/-- Exactly the sequential optional-array evaluation rule for absolute references. -/
def RawCircuit.evalAux? : RawCircuit → Array Bool → Option (Array Bool)
  | [], wires => some wires
  | g :: gs, wires => do
    let value₀ ← wires[g.input₀]?
    let value₁ ← wires[g.input₁]?
    evalAux? gs (wires.push (g.eval value₀ value₁))

/-- Last-gate output only; the empty raw list has no designated output. -/
def RawCircuit.eval? (c : RawCircuit) (input : List Bool) : Option Bool := do
  if c.isEmpty then none
  else
    let wires ← c.evalAux? input.toArray
    wires[input.length + c.length - 1]?

abbrev Parsed (n : Nat) := Σ m, Program n m

/-- Parse in one forward list traversal, appending each checked gate once. -/
def parseAux {n m : Nat} (c : RawCircuit) (p : Program n m) : Option (Parsed n) :=
  match c with
  | [] => some ⟨m, p⟩
  | g :: gs =>
    if h : g.WellFormedAt m then
      parseAux gs (.step p g.op g.negated₀ g.negated₁ ⟨g.input₀, h.1⟩ ⟨g.input₁, h.2⟩)
    else none

def parse (n : Nat) (c : RawCircuit) : Option (Parsed n) := parseAux c (.inputs n)

/-- The parser succeeds exactly when all references point backwards. -/
theorem parseAux_isSome_iff {n m : Nat} (c : RawCircuit) (p : Program n m) :
    (parseAux c p).isSome ↔ c.Ordered m := by
  induction c generalizing m with
  | nil => simp [parseAux, RawCircuit.Ordered]
  | cons g gs ih =>
    by_cases hg : g.WellFormedAt m
    · simp [parseAux, hg, ih, RawCircuit.Ordered]
    · simp [parseAux, hg, RawCircuit.Ordered]

theorem parse_isSome_iff (n : Nat) (c : RawCircuit) :
    (parse n c).isSome ↔ c.TopologicallyWellFormed n := by
  rw [parse, parseAux_isSome_iff, RawCircuit.ordered_iff_topological]

/-- Materialize a finite wire-value function in index order. -/
def values {n m : Nat} (p : Program n m) (x : Fin n → Bool) : Array Bool :=
  Array.ofFn (p.eval x)

@[simp] theorem size_values {n m : Nat} (p : Program n m) (x : Fin n → Bool) :
    (values p x).size = m := by simp [values]

@[simp] theorem get_values {n m : Nat} (p : Program n m) (x : Fin n → Bool)
    (i : Nat) (hi : i < m) :
    (values p x)[i]? = some (p.eval x ⟨i, hi⟩) := by
  simp [values, hi]

theorem values_step {n m : Nat} (p : Program n m) (g : RawGate)
    (h : g.WellFormedAt m) (x : Fin n → Bool) :
    values (.step p g.op g.negated₀ g.negated₁ ⟨g.input₀, h.1⟩ ⟨g.input₁, h.2⟩) x =
      (values p x).push
        (g.eval (p.eval x ⟨g.input₀, h.1⟩) (p.eval x ⟨g.input₁, h.2⟩)) := by
  rw [values, Array.ofFn_succ]
  simp [Program.eval, RawGate.eval, values, lastCasesDirect]

/-- Successful elaboration preserves the number of wires and source gates. -/
theorem parseAux_counts {n m : Nat} (c : RawCircuit) (p : Program n m)
    (q : Parsed n) (hq : parseAux c p = some q) :
    q.1 = m + c.length ∧ q.2.gates = p.gates + c.length := by
  induction c generalizing m with
  | nil =>
    simp only [parseAux, Option.some.injEq] at hq
    subst q
    simp
  | cons g gs ih =>
    simp only [parseAux] at hq
    split at hq
    · obtain ⟨hw, hg⟩ := ih _ hq
      simp only [Program.gates] at hg
      simp only [List.length_cons]
      constructor <;> omega
    · cases hq

/-- All-wire semantics agree with the iterative array evaluator, for every input. -/
theorem parseAux_eval {n m : Nat} (c : RawCircuit) (p : Program n m)
    (q : Parsed n) (hq : parseAux c p = some q) (x : Fin n → Bool) :
    c.evalAux? (values p x) = some (values q.2 x) := by
  induction c generalizing m with
  | nil =>
    simp only [parseAux, Option.some.injEq] at hq
    subst q
    rfl
  | cons g gs ih =>
    simp only [parseAux] at hq
    split at hq
    next hg =>
      rw [RawCircuit.evalAux?, get_values p x g.input₀ hg.1]
      rw [get_values p x g.input₁ hg.2]
      change RawCircuit.evalAux? gs ((values p x).push
        (g.eval (p.eval x ⟨g.input₀, hg.1⟩) (p.eval x ⟨g.input₁, hg.2⟩))) = _
      rw [← values_step p g hg x]
      exact ih _ hq
    next hg => cases hq

/-- The checked parser result exists by well-formedness, without choice. -/
def parsed (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n) : Parsed n :=
  (parse n c).get ((parse_isSome_iff n c).2 h)

@[simp] theorem parse_eq_some_parsed (n : Nat) (c : RawCircuit)
    (h : c.TopologicallyWellFormed n) : parse n c = some (parsed n c h) :=
  Option.eq_some_of_isSome _

theorem parsed_wires (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n) :
    (parsed n c h).1 = n + c.length :=
  (parseAux_counts c (.inputs n) _ (parse_eq_some_parsed n c h)).1

theorem parsed_gates (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n) :
    (parsed n c h).2.gates = c.length := by
  simpa [Program.gates] using
    (parseAux_counts c (.inputs n) _ (parse_eq_some_parsed n c h)).2

/-- Reindex only a proved-equal total wire count. -/
def castWires {n m k : Nat} (h : m = k) (p : Program n m) : Program n k := h ▸ p

@[simp] theorem gates_castWires {n m k : Nat} (h : m = k) (p : Program n m) :
    (castWires h p).gates = p.gates := by subst k; rfl

@[simp] theorem values_castWires {n m k : Nat} (h : m = k) (p : Program n m)
    (x : Fin n → Bool) : values (castWires h p) x = values p x := by subst k; rfl

/-- A total elaborator on syntactically well-formed raw lists. -/
def toProgram (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n) :
    Program n (n + c.length) :=
  castWires (parsed_wires n c h) (parsed n c h).2

@[simp] theorem gates_toProgram (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n) :
    (toProgram n c h).gates = c.length := by simp [toProgram, parsed_gates]

theorem eval_toProgram (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    (x : Fin n → Bool) :
    c.evalAux? (Array.ofFn x) = some (values (toProgram n c h) x) := by
  rw [toProgram, values_castWires]
  simpa only [values, Program.eval] using
    parseAux_eval c (.inputs n) _ (parse_eq_some_parsed n c h) x

/-- Real NAND syntax with every primary and intermediate source wire as an output. -/
def compileAll (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n) :
    Circuit n (n + c.length) := (toProgram n c h).compile

/-- Raw-list array evaluation and compiled all-wire outputs coincide. -/
theorem eval_compileAll (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    (x : Fin n → Bool) :
    c.evalAux? (Array.ofFn x) = some (Array.ofFn ((compileAll n c h).eval x)) := by
  simpa [compileAll, values] using eval_toProgram n c h x

theorem gates_compileAll_le (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n) :
    (compileAll n c h).gates ≤ 4 * c.length := by
  simpa [compileAll] using (toProgram n c h).gates_compile_le

theorem wires_compileAll_le (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n) :
    (compileAll n c h).wires ≤ n + 4 * c.length := by
  simpa [compileAll] using (toProgram n c h).wires_compile_le

/-- The optional evaluator accepts exactly the same topological inputs as the
parser, independently of the primary-input values. -/
theorem RawCircuit.evalAux_isSome_iff (c : RawCircuit) (wires : Array Bool) :
    (c.evalAux? wires).isSome ↔ c.Ordered wires.size := by
  induction c generalizing wires with
  | nil => simp [evalAux?, Ordered]
  | cons g gs ih =>
    by_cases hl : g.input₀ < wires.size
    · by_cases hr : g.input₁ < wires.size
      · simp [evalAux?, hl, hr, Option.bind,
          Ordered, RawGate.WellFormedAt, ih]
      · simp [evalAux?,
          hl, hr, Option.bind, Ordered, RawGate.WellFormedAt]
    · simp [evalAux?, hl, Option.bind,
        Ordered, RawGate.WellFormedAt]

/-- Parser and iterative evaluator have identical success/failure behavior. -/
theorem parse_isSome_eq_evalAux (n : Nat) (c : RawCircuit) (x : Fin n → Bool) :
    (parse n c).isSome = (c.evalAux? (Array.ofFn x)).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [parse_isSome_iff, RawCircuit.evalAux_isSome_iff, Array.size_ofFn,
    RawCircuit.ordered_iff_topological]

/-- A fully optional API also returns actual NAND syntax for unchecked raw lists. -/
def compile? (n : Nat) (c : RawCircuit) : Option (Σ m, Circuit n m) :=
  (parse n c).map (fun p => ⟨p.1, p.2.compile⟩)

theorem compile?_isSome_iff (n : Nat) (c : RawCircuit) :
    (compile? n c).isSome ↔ c.TopologicallyWellFormed n := by
  simp [compile?, parse_isSome_iff]

/-- Every successful optional compiler result is refined and linearly bounded;
combined with `compile?_isSome_iff`, no success hypothesis needs to be trusted. -/
theorem compile?_spec (n : Nat) (c : RawCircuit) (d : Σ m, Circuit n m)
    (hd : compile? n c = some d) :
    c.TopologicallyWellFormed n ∧ d.1 = n + c.length ∧
      d.2.gates ≤ 4 * c.length ∧
      ∀ x : Fin n → Bool,
        c.evalAux? (Array.ofFn x) = some (Array.ofFn (d.2.eval x)) := by
  cases hp : parse n c with
  | none => simp [compile?, hp] at hd
  | some p =>
    simp only [compile?, hp] at hd
    change some (⟨p.1, p.2.compile⟩ : Σ m, Circuit n m) = some d at hd
    have hd' := Option.some.inj hd
    subst d
    have hcounts := parseAux_counts c (.inputs n) p hp
    have htop : c.TopologicallyWellFormed n :=
      (parse_isSome_iff n c).mp (by simp [hp])
    refine ⟨htop, hcounts.1, ?_, ?_⟩
    · have hbound := p.2.gates_compile_le
      have hg : p.2.gates = c.length := by simpa [Program.gates] using hcounts.2
      simpa [hg] using hbound
    · intro x
      simpa [values, Program.eval] using parseAux_eval c (.inputs n) p hp x

/-- The elaborated source also supports any designated output bundle directly. -/
def toNetwork (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    {k : Nat} (output : Fin k → Fin (n + c.length)) : Network n k :=
  ⟨n + c.length, toProgram n c h, output⟩

def compileOutputs (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    {k : Nat} (output : Fin k → Fin (n + c.length)) : Circuit n k :=
  (toNetwork n c h output).compile

theorem compileOutputs_eq (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    {k : Nat} (output : Fin k → Fin (n + c.length)) :
    compileOutputs n c h output = (compileAll n c h).mapOutput output := rfl

/-- Querying any designated raw wire equals its compiled output bit. -/
theorem eval_compileOutputs (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    {k : Nat} (output : Fin k → Fin (n + c.length)) (x : Fin n → Bool) (i : Fin k) :
    (c.evalAux? (Array.ofFn x)).bind (fun wires => wires[(output i).val]?) =
      some ((compileOutputs n c h output).eval x i) := by
  rw [eval_compileAll]
  change (Array.ofFn ((compileAll n c h).eval x))[(output i).val]? = _
  simp [(output i).isLt, compileOutputs_eq]

theorem gates_compileOutputs_le (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    {k : Nat} (output : Fin k → Fin (n + c.length)) :
    (compileOutputs n c h output).gates ≤ 4 * c.length := by
  simpa [compileOutputs_eq] using gates_compileAll_le n c h

def lastWire (n : Nat) (c : RawCircuit) (hne : c ≠ []) : Fin (n + c.length) :=
  ⟨n + c.length - 1, by have := List.length_pos_iff.mpr hne; omega⟩

/-- The single-output convention used by the raw machine-facing schema. -/
def compileLast (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    (hne : c ≠ []) : Circuit n 1 :=
  compileOutputs n c h (fun _ => lastWire n c hne)

/-- Exact last-output optional-evaluator correspondence on every input vector. -/
theorem eval_compileLast (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    (hne : c ≠ []) (x : Fin n → Bool) :
    c.eval? (List.ofFn x) = some ((compileLast n c h hne).eval x 0) := by
  simpa [RawCircuit.eval?, hne, compileLast, lastWire] using
    eval_compileOutputs n c h (fun _ : Fin 1 => lastWire n c hne) x 0

/-- The same statement directly on arbitrary list-valued primary inputs. -/
theorem eval_compileLast_list (c : RawCircuit) (input : List Bool)
    (h : c.TopologicallyWellFormed input.length) (hne : c ≠ []) :
    c.eval? input = some ((compileLast input.length c h hne).eval input.get 0) := by
  simpa only [List.ofFn_get] using eval_compileLast input.length c h hne input.get

theorem gates_compileLast_le (n : Nat) (c : RawCircuit) (h : c.TopologicallyWellFormed n)
    (hne : c ≠ []) : (compileLast n c h hne).gates ≤ 4 * c.length :=
  gates_compileOutputs_le n c h _

@[simp] theorem RawCircuit.eval_empty (input : List Bool) :
    RawCircuit.eval? [] input = none := rfl

/-- With no primary inputs, only the empty all-wire program is well formed. -/
theorem RawCircuit.zero_input_iff_empty (c : RawCircuit) :
    c.TopologicallyWellFormed 0 ↔ c = [] := by
  cases c with
  | nil => simp
  | cons g gs => simp [RawGate.WellFormedAt]

/-- An earlier result is used twice and outputs can be reordered or duplicated. -/
def sharedRaw : RawCircuit :=
  [⟨.and, 0, 1, false, false⟩, ⟨.or, 2, 2, true, false⟩]

theorem sharedRaw_wf : sharedRaw.TopologicallyWellFormed 2 := by
  simp [sharedRaw, RawGate.WellFormedAt]

example : (toProgram 2 sharedRaw sharedRaw_wf).gates = 2 := by
  rw [gates_toProgram]
  rfl

example : sharedRaw.eval? [true, false] = some true := by decide
example : RawCircuit.evalAux? sharedRaw #[true, false] = some #[true, false, false, true] := by
  decide
example : parse 1 [⟨.and, 0, 1, false, false⟩] = none := rfl
example : RawCircuit.eval? [⟨.and, 0, 1, false, false⟩] [true] = none := by decide
example : (parse 0 []).isSome = true := by decide
example : RawCircuit.eval? [] [] = none := rfl

#eval ((compile? 2 sharedRaw).map fun c => c.2.gates)
#eval ((compile? 2 sharedRaw).map fun c => List.ofFn (c.2.eval ![true, false]))
#eval sharedRaw.eval? [true, false]
#eval parse 1 [⟨.and, 0, 1, false, false⟩] |>.isSome
#eval RawCircuit.eval? [⟨.and, 0, 1, false, false⟩] [true]

#print axioms parse_isSome_iff
#print axioms eval_compileAll
#print axioms gates_compileAll_le
#print axioms parse_isSome_eq_evalAux
#print axioms eval_compileLast
#print axioms compile?_spec

end NuSeal.Exploration.AndOrRawToNand
