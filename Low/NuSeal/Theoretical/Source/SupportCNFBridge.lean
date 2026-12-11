import Theoretical.Circuits.NandArithmetic
import Complexitylib.SAT.ThreeCNF
import Complexitylib.SAT.Encoding

/-!
Actual NuSeal NAND-support clauses translated to the locked upstream SAT syntax.
All semantics below use upstream list assignments, including its false default
for out-of-range variable reads. No acceptance-output gate is added.
-/
namespace NuSeal.Exploration.SupportCNFBridge

open NuSeal.Compiler NuSeal.NandArithmetic
namespace Upstream
abbrev Lit := Complexity.SAT.Lit
abbrev Clause := Complexity.SAT.Clause
abbrev CNF := Complexity.SAT.CNF
abbrev Assignment := Complexity.SAT.Assignment
end Upstream

def literal {w : Nat} (l : Literal (Fin w)) : Upstream.Lit :=
  ⟨l.positive, l.wire.val⟩

def clause {w : Nat} (c : Clause (Fin w)) : Upstream.Clause :=
  [literal c.first, literal c.second, literal c.third]

def formula {w : Nat} (cs : List (Clause (Fin w))) : Upstream.CNF := cs.map clause

def extract {w : Nat} (a : Upstream.Assignment) : Fin w → Bool :=
  fun i => Complexity.SAT.Assignment.get a i.val

@[simp] theorem extract_ofFn {w : Nat} (a : Fin w → Bool) :
    extract (List.ofFn a) = a := by
  funext i
  simp [extract, Complexity.SAT.Assignment.get]

 theorem extract_out_of_range {w : Nat} (a : Upstream.Assignment) (i : Fin w)
    (hi : a.length ≤ i.val) : extract a i = false := by
  simp [extract, Complexity.SAT.Assignment.get, List.getElem?_eq_none hi]

@[simp] theorem eval_literal {w : Nat} (a : Upstream.Assignment) (l : Literal (Fin w)) :
    Complexity.SAT.Lit.eval a (literal l) = l.eval (extract a) := by
  cases h : l.positive <;> cases ha : extract a l.wire <;>
    simp_all [literal, Complexity.SAT.Lit.eval, Literal.eval, extract]

@[simp] theorem eval_clause {w : Nat} (a : Upstream.Assignment) (c : Clause (Fin w)) :
    Complexity.SAT.Clause.eval a (clause c) = c.eval (extract a) := by
  simp [clause, Complexity.SAT.Clause.eval, Clause.eval, Bool.or_assoc]

@[simp] theorem eval_formula {w : Nat} (a : Upstream.Assignment) (cs : List (Clause (Fin w))) :
    Complexity.SAT.CNF.eval a (formula cs) = cs.all (fun c => c.eval (extract a)) := by
  simp [formula, Complexity.SAT.CNF.eval, List.all_map, Function.comp_def]

 theorem eval_formula_iff {w : Nat} (a : Upstream.Assignment)
    (cs : List (Clause (Fin w))) :
    Complexity.SAT.CNF.eval a (formula cs) = true ↔ ∀ c ∈ cs, c.eval (extract a) = true := by
  simp

 theorem eval_formula_ofFn_iff {w : Nat} (a : Fin w → Bool)
    (cs : List (Clause (Fin w))) :
    Complexity.SAT.CNF.eval (List.ofFn a) (formula cs) = true ↔
      ∀ c ∈ cs, c.eval a = true := by
  simp

 theorem formula_is3CNF {w : Nat} (cs : List (Clause (Fin w))) :
    Complexity.SAT.CNF.Is3CNF (formula cs) := by
  intro c hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  rfl

 theorem formula_satisfiable_iff {w : Nat} (cs : List (Clause (Fin w))) :
    Complexity.SAT.CNF.Satisfiable (formula cs) ↔
      ∃ a : Fin w → Bool, ∀ c ∈ cs, c.eval a = true := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨extract a, (eval_formula_iff a cs).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨List.ofFn a, (eval_formula_ofFn_iff a cs).mpr ha⟩

 theorem graph_pins_satisfiable_iff {n w : Nat} (p : NandProgram n w)
    (pins : List (Fin w × Bool)) :
    Complexity.SAT.CNF.Satisfiable (formula
      (p.clauses ++ pins.map (fun q => pinClause q.1 q.2))) ↔
      ∃ x : Fin n → Bool, ∀ q ∈ pins, p.eval x q.1 = q.2 := by
  rw [formula_satisfiable_iff]
  simp only [List.forall_mem_append, List.forall_mem_map,
    pinClause_iff, NandProgram.clauses_iff_consistent]
  constructor
  · rintro ⟨a, hc, hp⟩
    refine ⟨p.inputView a, ?_⟩
    rw [p.every_assignment_evaluates a hc]
    exact hp
  · rintro ⟨x, hx⟩
    exact ⟨p.eval x, p.eval_consistent x, hx⟩

/-- A support instance has just graph clauses, one false-choice pin, and key pins. -/
def supportClauses {r k : Nat} (f : Circuit (1 + r) k) (key : Fin k → Bool) :
    List (Clause (Fin f.wires)) :=
  f.program.clauses ++ [pinClause (f.program.inputWire 0) false] ++
    List.ofFn (fun i : Fin k => pinClause (f.output i) (key i))

def supportCNF {r k : Nat} (f : Circuit (1 + r) k) (key : Fin k → Bool) : Upstream.CNF :=
  formula (supportClauses f key)

 theorem supportCNF_is3CNF {r k : Nat} (f : Circuit (1 + r) k) (key : Fin k → Bool) :
    Complexity.SAT.CNF.Is3CNF (supportCNF f key) := formula_is3CNF _

 theorem supportClauses_length {r k : Nat} (f : Circuit (1 + r) k) (key : Fin k → Bool) :
    (supportClauses f key).length = 3 * f.gates + 1 + k := by
  simp [supportClauses, NandProgram.clauses_length, Circuit.gates]
  omega

 theorem support_clauses_iff {r k : Nat} (f : Circuit (1 + r) k) (key : Fin k → Bool)
    (a : Fin f.wires → Bool) :
    (∀ c ∈ supportClauses f key, c.eval a = true) ↔
      f.program.consistent a ∧ a (f.program.inputWire 0) = false ∧
        ∀ i, a (f.output i) = key i := by
  simp only [supportClauses, List.forall_mem_append, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, implies_true, and_true,
    NandProgram.clauses_iff_consistent, pinClause_iff]
  have ho : (∀ c ∈ List.ofFn (fun i : Fin k => pinClause (f.output i) (key i)), c.eval a = true) ↔
      ∀ i, a (f.output i) = key i := by
    constructor
    · intro h i
      apply (pinClause_iff _ _ _).mp
      exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro h c hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact (pinClause_iff _ _ _).mpr (h i)
  rw [ho, and_assoc]

/-- The choice bit is genuinely fixed to false; every other input is extracted. -/
 theorem canonical_inputs {r : Nat} (x : Fin (1 + r) → Bool) (hx : x 0 = false) :
    Fin.append (fun _ : Fin 1 => false) (fun i : Fin r => x (i.natAdd 1)) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : j = 0 := Fin.eq_zero j
    subst j
    have hz : (0 : Fin 1).castAdd r = (0 : Fin (1 + r)) := by apply Fin.ext; simp
    rw [Fin.append_left, hz]
    exact hx.symm
  · simp

/-- Exact support semantics, for all keys and including zero tape/key widths. -/
 theorem supportCNF_satisfiable_iff {r k : Nat} (f : Circuit (1 + r) k)
    (key : Fin k → Bool) :
    Complexity.SAT.CNF.Satisfiable (supportCNF f key) ↔
      ∃ tape : Fin r → Bool, f.eval (Fin.append (fun _ : Fin 1 => false) tape) = key := by
  rw [supportCNF, formula_satisfiable_iff]
  simp only [support_clauses_iff]
  constructor
  · rintro ⟨a, hc, hz, hk⟩
    let x := f.program.inputView a
    have hx : x 0 = false := by
      simpa only [x, NandProgram.inputView_inputWire] using hz
    refine ⟨fun i => x (i.natAdd 1), ?_⟩
    rw [canonical_inputs x hx]
    funext i
    change f.program.eval (f.program.inputView a) (f.output i) = key i
    rw [f.program.every_assignment_evaluates a hc]
    exact hk i
  · rintro ⟨tape, htape⟩
    let x := Fin.append (fun _ : Fin 1 => false) tape
    refine ⟨f.program.eval x, f.program.eval_consistent x, ?_, ?_⟩
    · rw [NandProgram.eval_inputWire]
      have hz : (0 : Fin 1).castAdd r = (0 : Fin (1 + r)) := by apply Fin.ext; simp
      rw [← hz]
      exact Fin.append_left _ _ _
    · intro i
      exact congrFun htape i

/-- Empty output keys impose no extra acceptance condition. -/
 theorem supportCNF_zero_key_satisfiable {r : Nat} (f : Circuit (1 + r) 0)
    (key : Fin 0 → Bool) : Complexity.SAT.CNF.Satisfiable (supportCNF f key) := by
  apply (supportCNF_satisfiable_iff f key).mpr
  refine ⟨fun _ => false, ?_⟩
  funext i
  exact Fin.elim0 i

end NuSeal.Exploration.SupportCNFBridge
