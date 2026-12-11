import Theoretical.Compiler.CompilerCompCircuitInitial
import Theoretical.Compiler.CompilerSignedPayloadWord

/-!
# Original forward assignment and clause slacks as NAND syntax

Descriptor bits are ordinary circuit inputs. Clause pins retain their original
polarity, and the low/high slacks agree on every wire assignment, including a
false output pin. No acceptance assumption is used by these constructions.
-/
namespace NuSeal.CompilerFwdCircuit
open Compiler CompilerCompCircuit NandArithmetic

/-- A fixed literal needs at most one NAND gate. -/
def literalCircuit {n v : Nat} (wires : Fin v → Fin n) (l : Literal (Fin v)) : Circuit n 1 :=
  if l.positive then Circuit.select (fun _ => wires l.wire)
  else Circuit.not.relabel (fun _ => wires l.wire)

@[simp] theorem literalCircuit_eval {n v : Nat} (wires : Fin v → Fin n)
    (l : Literal (Fin v)) (x : Fin n → Bool) :
    (literalCircuit wires l).eval x 0 = l.eval (x ∘ wires) := by
  cases h : l.positive <;> simp [literalCircuit, Literal.eval, h, Function.comp_def]

theorem literalCircuit_gates_le {n v : Nat} (wires : Fin v → Fin n)
    (l : Literal (Fin v)) : (literalCircuit wires l).gates ≤ 1 := by
  cases h : l.positive <;> simp [literalCircuit, h]

/-- A pin literal is equality of its actual wire and dynamic polarity bit. -/
def pinLiteralCircuit {n v : Nat} (wires : Fin v → Fin n) (wire : Fin v)
    (polarity : Fin n) : Circuit n 1 :=
  (Circuit.xor.relabel (fun i => if i = 0 then wires wire else polarity)).comp Circuit.not

@[simp] theorem pinLiteralCircuit_eval {n v : Nat} (wires : Fin v → Fin n)
    (wire : Fin v) (polarity : Fin n) (x : Fin n → Bool) :
    (pinLiteralCircuit wires wire polarity).eval x 0 =
      (pinClause wire (x polarity)).first.eval (x ∘ wires) := by
  simp only [pinLiteralCircuit, Circuit.eval_comp, Circuit.eval_not, Circuit.eval_relabel,
    Circuit.eval_xor, Function.comp_apply, ↓reduceIte]
  cases h : x (wires wire) <;> cases hp : x polarity <;>
    simp [pinClause, unitClause, Literal.eval, h, hp]

@[simp] theorem pinLiteralCircuit_gates {n v : Nat} (wires : Fin v → Fin n)
    (wire : Fin v) (polarity : Fin n) : (pinLiteralCircuit wires wire polarity).gates = 5 := by
  simp [pinLiteralCircuit]

def clauseLiteral (c : Clause (Fin v)) (i : Fin 3) : Literal (Fin v) :=
  if i = 0 then c.first else if i = 1 then c.second else c.third

/-- All three literals, preserving repetitions and descriptor-controlled pins. -/
def clauseLiteralsCircuit {n v : Nat} (wires : Fin v → Fin n)
    (spec : ClauseSpec (Fin v) n) : Circuit n 3 :=
  Circuit.bundle (fun i => match spec with
    | .fixed c => literalCircuit wires (clauseLiteral c i)
    | .pin wire polarity => pinLiteralCircuit wires wire polarity)

theorem clauseLiteralsCircuit_eval {n v : Nat} (wires : Fin v → Fin n)
    (spec : ClauseSpec (Fin v) n) (x : Fin n → Bool) (i : Fin 3) :
    (clauseLiteralsCircuit wires spec).eval x i =
      (clauseLiteral (spec.eval x) i).eval (x ∘ wires) := by
  cases spec with
  | fixed c => simp [clauseLiteralsCircuit, ClauseSpec.eval]
  | pin wire polarity =>
    simp only [clauseLiteralsCircuit, Circuit.eval_bundle, pinLiteralCircuit_eval,
      ClauseSpec.eval]
    fin_cases i <;> rfl

theorem clauseLiteralsCircuit_gates_le {n v : Nat} (wires : Fin v → Fin n)
    (spec : ClauseSpec (Fin v) n) : (clauseLiteralsCircuit wires spec).gates ≤ 15 := by
  rw [clauseLiteralsCircuit, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _ : Fin 3, 5 := by
      apply Finset.sum_le_sum
      intro i _
      cases spec with
      | fixed c => exact (literalCircuit_gates_le wires _).trans (by decide)
      | pin wire polarity => simp
    _ = 15 := by simp

/-- Exactly two true literals, rather than a saturating or accepting-only slack. -/
def lowSlackCircuit : Circuit 3 1 :=
  Circuit.fullAdder.comp
    (((Circuit.not.relabel (fun _ => (0 : Fin 2))).fanout
      (Circuit.select (fun _ : Fin 1 => (1 : Fin 2)))).comp Circuit.and)

def highSlackCircuit : Circuit 3 1 :=
  ((Circuit.and.relabel (fun i => if i = 0 then (0 : Fin 3) else 1)).fanout
    (Circuit.select (fun _ : Fin 1 => (2 : Fin 3)))).comp Circuit.and

@[simp] theorem lowSlackCircuit_eval (x : Fin 3 → Bool) :
    lowSlackCircuit.eval x 0 = slackLow (x 0) (x 1) (x 2) := by
  simp only [lowSlackCircuit, Circuit.eval_comp, Circuit.eval_andPair,
    Circuit.eval_relabel, Circuit.eval_not, Circuit.eval_fullAdder, Circuit.eval_select,
    Function.comp_apply, Fin.cases_zero]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    norm_num [slackLow, bitInt, h0, h1, h2] <;> decide

@[simp] theorem highSlackCircuit_eval (x : Fin 3 → Bool) :
    highSlackCircuit.eval x 0 = slackHigh (x 0) (x 1) (x 2) := by
  simp [highSlackCircuit, slackHigh, Fin.append, Fin.addCases, Function.comp_def]

@[simp] theorem lowSlackCircuit_gates : lowSlackCircuit.gates = 22 := by
  simp [lowSlackCircuit]
@[simp] theorem highSlackCircuit_gates : highSlackCircuit.gates = 4 := by
  simp [highSlackCircuit]

/-- One actual extended-assignment coordinate of the original Fwd. -/
def extendedCircuit {n v c : Nat} (wires : Fin v → Fin n)
    (specs : Fin c → ClauseSpec (Fin v) n) : ExtendedVar (Fin v) (Fin c) → Circuit n 1
  | .inl wire => Circuit.select (fun _ => wires wire)
  | .inr (clause, false) => (clauseLiteralsCircuit wires (specs clause)).comp lowSlackCircuit
  | .inr (clause, true) => (clauseLiteralsCircuit wires (specs clause)).comp highSlackCircuit

theorem extendedCircuit_eval {n v c : Nat} (wires : Fin v → Fin n)
    (specs : Fin c → ClauseSpec (Fin v) n) (x : Fin n → Bool)
    (i : ExtendedVar (Fin v) (Fin c)) :
    (extendedCircuit wires specs i).eval x 0 =
      extendedAssignment (fun j => (specs j).eval x) (x ∘ wires) i := by
  rcases i with wire | ⟨clause, high⟩
  · rfl
  · cases high <;>
      simp [extendedCircuit, extendedAssignment, clauseLiteralsCircuit_eval, clauseLiteral]

theorem extendedCircuit_gates_le {n v c : Nat} (wires : Fin v → Fin n)
    (specs : Fin c → ClauseSpec (Fin v) n) (i : ExtendedVar (Fin v) (Fin c)) :
    (extendedCircuit wires specs i).gates ≤ 37 := by
  rcases i with wire | ⟨clause, high⟩
  · simp [extendedCircuit]
  · have h := clauseLiteralsCircuit_gates_le wires (specs clause)
    cases high <;> simp [extendedCircuit] <;> omega

end NuSeal.CompilerFwdCircuit
