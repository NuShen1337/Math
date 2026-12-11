import Theoretical.Compiler.CompilerCNF

/-!
# Fixed-topology NAND programs to the original three-clause encoding

The graph is supplied as ordinary finite syntax. All of its wires, including
redundant gates, remain in the output CNF. Descriptions/constants are pinned by
unit clauses, and unit literals are repeated three times. A bounded evaluator's
machine-to-graph construction is a separate external syntax obligation; no
functional-correctness field or cryptographic assumption is smuggled in here.
-/
namespace NuSeal.Compiler

inductive NandProgram : Nat → Nat → Type
  | inputs (n : Nat) : NandProgram n n
  | step {n m : Nat} (prev : NandProgram n m) (left right : Fin m) :
      NandProgram n (m + 1)

def NandProgram.eval {n m : Nat} (p : NandProgram n m) (x : Fin n → Bool) :
    Fin m → Bool :=
  match p with
  | .inputs _ => x
  | .step prev left right =>
    Fin.lastCases (!(prev.eval x left && prev.eval x right)) (prev.eval x)

/-- Input extraction is total, including on unsatisfying wire assignments. -/
def NandProgram.inputView {n m : Nat} (p : NandProgram n m)
    (a : Fin m → Bool) : Fin n → Bool :=
  match p with
  | .inputs _ => a
  | .step prev _ _ => prev.inputView (fun i => a i.castSucc)

def Literal.map {V W : Type*} (f : V → W) (l : Literal V) : Literal W :=
  ⟨f l.wire, l.positive⟩

def Clause.map {V W : Type*} (f : V → W) (c : Clause V) : Clause W :=
  ⟨c.first.map f, c.second.map f, c.third.map f⟩

theorem literal_map_eval {V W : Type*} (f : V → W) (l : Literal V) (a : W → Bool) :
    (l.map f).eval a = l.eval (a ∘ f) := by
  rfl

theorem clause_map_eval {V W : Type*} (f : V → W) (c : Clause V) (a : W → Bool) :
    (c.map f).eval a = c.eval (a ∘ f) := by
  simp [Clause.map, Clause.eval, literal_map_eval]

/-- Exactly three clauses per gate, in chronological gate order. -/
def NandProgram.clauses {n m : Nat} (p : NandProgram n m) : List (Clause (Fin m)) :=
  match p with
  | .inputs _ => []
  | .step prev left right =>
    prev.clauses.map (Clause.map Fin.castSucc) ++
      [nandFirst left.castSucc (Fin.last _), nandSecond right.castSucc (Fin.last _),
       nandThird left.castSucc right.castSucc (Fin.last _)]

def NandProgram.gates {n m : Nat} (p : NandProgram n m) : Nat :=
  match p with
  | .inputs _ => 0
  | .step prev _ _ => prev.gates + 1

theorem NandProgram.clauses_length {n m : Nat} (p : NandProgram n m) :
    p.clauses.length = 3 * p.gates := by
  induction p with
  | inputs => simp [clauses, gates]
  | step prev left right ih => simp [clauses, gates, ih]; omega

theorem NandProgram.wire_count {n m : Nat} (p : NandProgram n m) :
    m = n + p.gates := by
  induction p with
  | inputs => simp [gates]
  | step prev left right ih => simp [gates]; omega

/-- Append a second graph whose input wires are the first graph's full output.
All graph slots remain explicit; this is the compositional bounded-unrolling operation. -/
def NandProgram.compose {n m k : Nat} (p : NandProgram n m) (q : NandProgram m k) :
    NandProgram n k :=
  match q with
  | .inputs _ => p
  | .step prev left right => .step (p.compose prev) left right

theorem NandProgram.eval_compose {n m k : Nat}
    (p : NandProgram n m) (q : NandProgram m k) (x : Fin n → Bool) :
    (p.compose q).eval x = q.eval (p.eval x) := by
  induction q with
  | inputs => rfl
  | step prev left right ih => simp [compose, eval, ih]

theorem NandProgram.gates_compose {n m k : Nat}
    (p : NandProgram n m) (q : NandProgram m k) :
    (p.compose q).gates = p.gates + q.gates := by
  induction q with
  | inputs => simp [compose, gates]
  | step prev left right ih => simp [compose, gates, ih, Nat.add_assoc]

def NandProgram.consistent {n m : Nat} (p : NandProgram n m) (a : Fin m → Bool) : Prop :=
  match p with
  | .inputs _ => True
  | .step prev left right =>
    prev.consistent (fun i => a i.castSucc) ∧
      a (Fin.last _) = !(a left.castSucc && a right.castSucc)

theorem NandProgram.clauses_iff_consistent {n m : Nat}
    (p : NandProgram n m) (a : Fin m → Bool) :
    (∀ c ∈ p.clauses, c.eval a = true) ↔ p.consistent a := by
  induction p with
  | inputs => simp [clauses, consistent]
  | step prev left right ih =>
    simp only [clauses, List.forall_mem_append, List.forall_mem_map, clause_map_eval,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true, nand_clauses_iff, consistent]
    exact and_congr (ih _) Iff.rfl

theorem NandProgram.eval_consistent {n m : Nat} (p : NandProgram n m) (x : Fin n → Bool) :
    p.consistent (p.eval x) := by
  induction p with
  | inputs => trivial
  | step prev left right ih =>
    simp only [consistent, eval, Fin.lastCases_castSucc, Fin.lastCases_last]
    exact ⟨ih, True.intro⟩

theorem NandProgram.inputView_eval {n m : Nat} (p : NandProgram n m) (x : Fin n → Bool) :
    p.inputView (p.eval x) = x := by
  induction p with
  | inputs => rfl
  | step prev left right ih => simpa [inputView, eval] using ih

theorem NandProgram.every_assignment_evaluates {n m : Nat}
    (p : NandProgram n m) (a : Fin m → Bool) (ha : p.consistent a) :
    p.eval (p.inputView a) = a := by
  induction p with
  | inputs => rfl
  | @step m prev left right ih =>
    have hp := ih (fun i => a i.castSucc) ha.1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [eval, inputView, hp] using ha.2.symm
    · simp [eval, inputView, hp]

/-- Public fixed-topology program instance. Pins describe input description
bits/constants or any other required wire value; acceptance is output one. -/
structure PinnedProgram (n m : Nat) where
  program : NandProgram n m
  pins : List (Fin m × Bool)
  output : Fin m

def pinClause {V : Type*} (v : V) (b : Bool) : Clause V :=
  unitClause ⟨v, b⟩

theorem pinClause_iff {V : Type*} (v : V) (b : Bool) (a : V → Bool) :
    (pinClause v b).eval a = true ↔ a v = b := by
  rw [pinClause, unitClause_iff]
  cases b <;> cases ha : a v <;> simp [Literal.eval, ha]

def PinnedProgram.clauses {n m : Nat} (p : PinnedProgram n m) : List (Clause (Fin m)) :=
  p.program.clauses ++ p.pins.map (fun q => pinClause q.1 q.2) ++
    [pinClause p.output true]

theorem PinnedProgram.clauses_length {n m : Nat} (p : PinnedProgram n m) :
    p.clauses.length = 3 * p.program.gates + p.pins.length + 1 := by
  simp [clauses, NandProgram.clauses_length, Nat.add_assoc]

def PinnedProgram.Accepts {n m : Nat} (p : PinnedProgram n m) (x : Fin n → Bool) : Prop :=
  (∀ q ∈ p.pins, p.program.eval x q.1 = q.2) ∧ p.program.eval x p.output = true

theorem PinnedProgram.clauses_iff {n m : Nat} (p : PinnedProgram n m) (a : Fin m → Bool) :
    (∀ c ∈ p.clauses, c.eval a = true) ↔
      p.program.consistent a ∧ (∀ q ∈ p.pins, a q.1 = q.2) ∧ a p.output = true := by
  simp only [clauses, List.forall_mem_append, List.forall_mem_map,
    List.mem_singleton, forall_eq, pinClause_iff, NandProgram.clauses_iff_consistent]
  tauto

theorem PinnedProgram.forward_satisfies {n m : Nat} (p : PinnedProgram n m)
    (x : Fin n → Bool) (hx : p.Accepts x) :
    ∀ c ∈ p.clauses, c.eval (p.program.eval x) = true :=
  (p.clauses_iff _).mpr ⟨p.program.eval_consistent x, hx⟩

theorem PinnedProgram.every_assignment_accepts {n m : Nat} (p : PinnedProgram n m)
    (a : Fin m → Bool) (ha : ∀ c ∈ p.clauses, c.eval a = true) :
    p.Accepts (p.program.inputView a) := by
  have h := (p.clauses_iff a).mp ha
  unfold Accepts
  rw [p.program.every_assignment_evaluates a h.1]
  exact h.2

end NuSeal.Compiler
