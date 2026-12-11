import Theoretical.Compiler.CompilerCircuit
import Theoretical.Compiler.CompilerPins

/-!
# Original compiler's concrete graph-to-short-answer pipeline

This joins fixed-topology NAND evaluation, its actual CNF list, the original
two Boolean slack variables per clause, generated base-four norm pins, and
all 256 integer coefficients. The input contains no correctness certificate.
Numeric dimension/no-wrap bounds and the evaluator-machine-to-NAND translation
are separate, explicitly visible obligations.
-/
namespace NuSeal.Compiler

abbrev PinnedProgram.ClauseIndex {n m : Nat} (p : PinnedProgram n m) :=
  Fin p.clauses.length

abbrev PinnedProgram.Variable {n m : Nat} (p : PinnedProgram n m) :=
  ExtendedVar (Fin m) p.ClauseIndex

def PinnedProgram.clauseTable {n m : Nat} (p : PinnedProgram n m)
    (c : p.ClauseIndex) : Clause (Fin m) := p.clauses.get c

def PinnedProgram.booleanCount {n m : Nat} (p : PinnedProgram n m) : Nat :=
  m + 2 * p.clauses.length

theorem PinnedProgram.variable_card {n m : Nat} (p : PinnedProgram n m) :
    Fintype.card p.Variable = p.booleanCount := by
  simp [Variable, ExtendedVar, ClauseIndex, booleanCount, Nat.mul_comm]

def PinnedProgram.pinRemainder {n m : Nat} (p : PinnedProgram n m) (B : Nat) : Nat :=
  B ^ 2 - p.booleanCount

abbrev PinnedProgram.PinIndex {n m : Nat} (p : PinnedProgram n m) (B : Nat) :=
  Fin (pinList (p.pinRemainder B)).length

abbrev PinnedProgram.RawAnswer {n m : Nat} (p : PinnedProgram n m) (B : Nat) (F : Type*) :=
  Answer p.Variable (p.PinIndex B) F (Fin 256)

/-- Explicit relation data depend on the circuit and public numeric parameters,
never on the accepting input. All 256 coefficient coordinates are checked. -/
def PinnedProgram.Comp {n m : Nat} (p : PinnedProgram n m)
    (B q : Nat) {F : Type*} [Fintype F] (a : p.RawAnswer B F) : Prop :=
  compileRelation p.clauseTable (pinProfile (p.pinRemainder B)) 0 q B a

/-- Run the fixed graph, compute the uniquely determined slacks, emit generated
norm-filling pins, and set every filler/nonconstant coefficient to zero. -/
def PinnedProgram.Fwd {n m : Nat} (p : PinnedProgram n m)
    (B : Nat) (F : Type*) (x : Fin n → Bool) : p.RawAnswer B F :=
  forward p.clauseTable (pinProfile (p.pinRemainder B)) 0 (p.program.eval x)

/-- Read Boolean positive tracks and then read the graph's actual input wires. -/
def PinnedProgram.Ext {n m : Nat} (p : PinnedProgram n m)
    (B : Nat) {F : Type*} (a : p.RawAnswer B F) : Fin n → Bool :=
  p.program.inputView (extract a 0)

theorem PinnedProgram.generated_budget {n m : Nat} (p : PinnedProgram n m)
    (B : Nat) (hB : p.booleanCount ≤ B ^ 2) :
    energy (pinProfile (p.pinRemainder B)) + Fintype.card p.Variable = (B : Int) ^ 2 := by
  rw [p.variable_card]
  exact generated_pin_budget B p.booleanCount hB

theorem PinnedProgram.Fwd_complete {n m : Nat} (p : PinnedProgram n m)
    (B q : Nat) (F : Type*) [Fintype F] (x : Fin n → Bool)
    (hx : p.Accepts x) (hB : p.booleanCount ≤ B ^ 2) :
    p.Comp B q (p.Fwd B F x) := by
  apply forward_complete
  · intro c
    exact p.forward_satisfies x hx (p.clauses.get c) (List.get_mem _ _)
  · exact p.generated_budget B hB

/-- Every integer answer, including an adversarial answer unrelated to Fwd,
extracts to an accepting graph input under the original no-wrap bounds. -/
theorem PinnedProgram.every_answer_Ext {n m : Nat} (p : PinnedProgram n m)
    (B q : Nat) {F : Type*} [Fintype F]
    (hB : p.booleanCount ≤ B ^ 2) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (a : p.RawAnswer B F) (ha : p.Comp B q a) : p.Accepts (p.Ext B a) := by
  have hc := every_answer_extracts p.clauseTable (pinProfile (p.pinRemainder B)) 0
    q B (Int.natCast_nonneg _) (by exact_mod_cast hq) (by exact_mod_cast hq4)
    (pinProfile_abs_le B p.booleanCount) (p.generated_budget B hB) a ha
  apply p.every_assignment_accepts (extract a 0)
  intro c hcList
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hcList
  simpa only [clauseTable, hi] using hc i

theorem PinnedProgram.Ext_Fwd {n m : Nat} (p : PinnedProgram n m)
    (B : Nat) (F : Type*) (x : Fin n → Bool) : p.Ext B (p.Fwd B F x) = x := by
  unfold Ext Fwd
  rw [extract_forward]
  exact p.program.inputView_eval x

/-- Existential equivalence is derived from the stronger constructive algorithms. -/
theorem PinnedProgram.comp_iff_accepts {n m : Nat} (p : PinnedProgram n m)
    (B q : Nat) (F : Type*) [Fintype F]
    (hB : p.booleanCount ≤ B ^ 2) (hq : 2 * B + 1 < q) (hq4 : 4 < q) :
    (∃ a : p.RawAnswer B F, p.Comp B q a) ↔ ∃ x, p.Accepts x := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨p.Ext B a, p.every_answer_Ext B q hB hq hq4 a ha⟩
  · rintro ⟨x, hx⟩
    exact ⟨p.Fwd B F x, p.Fwd_complete B q F x hx hB⟩

end NuSeal.Compiler
