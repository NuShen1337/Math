import Theoretical.Compiler.CompilerFwdCircuitCoefficient

set_option backward.isDefEq.respectTransparency false

/-! # One honest-forward evaluator fixed before descriptor, tape, and point -/
noncomputable section
namespace NuSeal.CompilerFwdCircuit
open Compiler CompilerCompCircuit CompilerMatrix NandArithmetic SourceEncoding
open scoped BigOperators

abbrev params {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :=
  (commonProgram g).compilerParameters N
abbrev inputLength {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  commonInputLength g N + a
abbrev workLength {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  (inputLength g N + 2) + m
abbrev width {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  magnitudeWidth (params g N).radius
abbrev payloadLength {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  ((params g N).width * 256) * (width g N+1)

def input {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) : Fin (inputLength g N) → Bool :=
  Fin.append (Fin.append code tape) point

def codeSlot {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (i : Fin s) :
    Fin (workLength g N) := (((i.castAdd ((commonProgram g).rawTapeLength N)).castAdd a).castAdd 2).castAdd m

def tapeSlot {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (i : Fin ((commonProgram g).rawTapeLength N)) : Fin (workLength g N) :=
  (((i.natAdd s).castAdd a).castAdd 2).castAdd m

def wireSlot {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (i : Fin m) :
    Fin (workLength g N) := i.natAdd (inputLength g N+2)
def zero {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Fin (workLength g N) :=
  (KESelectorCircuit.zero (inputLength g N)).castAdd m
def one {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Fin (workLength g N) :=
  (KESelectorCircuit.one (inputLength g N)).castAdd m

def evaluatorMap {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Fin (s+(a+2)) → Fin (inputLength g N+2) :=
  Fin.addCases (fun i => ((i.castAdd ((commonProgram g).rawTapeLength N)).castAdd a).castAdd 2)
    (Fin.addCases (fun i => (i.natAdd (commonInputLength g N)).castAdd 2)
      (fun i => i.natAdd (inputLength g N)))

theorem evaluatorMap_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) :
    KESelectorCircuit.pinned (input g N code tape point) ∘ evaluatorMap g N = evaluatorInputs code point := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [evaluatorMap, input, evaluatorInputs]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [evaluatorMap, input, evaluatorInputs, KESelectorCircuit.pinned]

/-- Exactly the original NAND program, after three gates derive both constants. -/
def evaluationCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (inputLength g N) (workLength g N) :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants ((commonSeed g N).castAdd a))).comp
    ((Circuit.select id).fanout (rewireProgram g.program (evaluatorMap g N)))

def evaluationBits {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) : Fin (workLength g N) → Bool :=
  Fin.append (KESelectorCircuit.pinned (input g N code tape point))
    (g.program.eval (evaluatorInputs code point))

theorem evaluationCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) :
    (evaluationCircuit g N).eval (input g N code tape point) = evaluationBits g N code tape point := by
  simp only [evaluationCircuit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    KESelectorCircuit.constants_eval, Function.comp_id, eval_rewireProgram]
  change Fin.append (KESelectorCircuit.pinned (input g N code tape point))
    (g.program.eval (KESelectorCircuit.pinned (input g N code tape point) ∘ evaluatorMap g N)) = _
  rw [evaluatorMap_eval]
  rfl

@[simp] theorem evaluationCircuit_gates {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (evaluationCircuit g N).gates = 3+g.program.gates := by
  simp [evaluationCircuit, gates_rewireProgram]

@[simp] theorem evaluationBits_zero {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) : evaluationBits g N code tape point (zero g N) = false := by
  simp [evaluationBits, zero]
@[simp] theorem evaluationBits_one {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) : evaluationBits g N code tape point (one g N) = true := by
  simp [evaluationBits, one]
@[simp] theorem evaluationBits_code {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) (i : Fin s) : evaluationBits g N code tape point (codeSlot g N i) = code i := by
  simp [evaluationBits, codeSlot, input]
@[simp] theorem evaluationBits_tape {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) (i : Fin ((commonProgram g).rawTapeLength N)) :
    evaluationBits g N code tape point (tapeSlot g N i) = tape i := by
  simp [evaluationBits, tapeSlot, input]
@[simp] theorem evaluationBits_wire {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) (i : Fin m) :
    evaluationBits g N code tape point (wireSlot g N i) = g.program.eval (evaluatorInputs code point) i := by
  simp [evaluationBits, wireSlot]

def specs {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (c : Fin (params g N).c) :
    ClauseSpec (Fin m) (workLength g N) :=
  ((descriptorSpecs g).get (Fin.cast (descriptorSpecs_length g).symm c)).relabel (codeSlot g N)

theorem specs_original {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) (c : Fin (params g N).c) :
    (specs g N c).eval (evaluationBits g N code tape point) = commonClauseTable g code c := by
  rw [specs, ClauseSpec.eval_relabel]
  have he : evaluationBits g N code tape point ∘ codeSlot g N = code := by funext i; simp
  rw [he]
  simp only [commonClauseTable, PinnedProgram.clauseTable, List.get_eq_getElem, Fin.val_cast,
    ← descriptorSpecs_eval g code, List.getElem_map]

def unmixedWord {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (j : Fin (params g N).width) (k : Fin 256) : Circuit (workLength g N) (width g N+1) :=
  forwardCoefficientCircuit (zero g N) (one g N) (width g N) (wireSlot g N) (specs g N)
    (pinProfile (params g N).remainder) ((parameterColumnLayout (params g N)).symm j) k

theorem unmixedWord_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) (j : Fin (params g N).width) (k : Fin 256) :
    (unmixedWord g N j k).eval (evaluationBits g N code tape point) = fun b =>
      bitToBool (encodeCoefficient (width g N)
        (parameterForward (params g N) (commonClauseTable g code)
          (g.program.eval (evaluatorInputs code point)) j k) b) := by
  rw [unmixedWord, forwardCoefficientCircuit_eval _ _ _ _ _ _ _ _ _
    (evaluationBits_zero g N code tape point) (evaluationBits_one g N code tape point)]
  simp only [specs_original]
  have he : evaluationBits g N code tape point ∘ wireSlot g N =
      g.program.eval (evaluatorInputs code point) := by funext i; simp
  rw [he]
  rfl

@[simp] theorem unmixedWord_gates_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (j : Fin (params g N).width) (k : Fin 256) :
    (unmixedWord g N j k).gates ≤ 38+8*(width g N+1) :=
  forwardCoefficientCircuit_gates_le _ _ _ _ _ _ _ _

/-- All 256 coefficients of every block are emitted in original column order. -/
def unmixedCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (workLength g N) (workLength g N + payloadLength g N) :=
  (Circuit.select id).fanout (Circuit.bundle (fun out : Fin (payloadLength g N) =>
    let cb : Fin ((params g N).width*256) × Fin (width g N+1) := finProdFinEquiv.symm out
    let jk : Fin (params g N).width × Fin 256 := finProdFinEquiv.symm cb.1
    (unmixedWord g N jk.1 jk.2).mapOutput (fun _ : Fin 1 => cb.2)))

def payloadSlot {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (j : Fin (params g N).width) (k : Fin 256) (b : Fin (width g N+1)) :
    Fin (workLength g N + payloadLength g N) :=
  (finProdFinEquiv (finProdFinEquiv (j,k),b)).natAdd (workLength g N)

@[simp] theorem unmixedCircuit_raw {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (workLength g N) → Bool) (i : Fin (workLength g N)) :
    (unmixedCircuit g N).eval x (i.castAdd (payloadLength g N)) = x i := by
  simp [unmixedCircuit]

theorem unmixedCircuit_word {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (workLength g N) → Bool) (j : Fin (params g N).width) (k : Fin 256) :
    (fun b => (unmixedCircuit g N).eval x (payloadSlot g N j k b)) = (unmixedWord g N j k).eval x := by
  funext b
  simp only [unmixedCircuit, payloadSlot, Circuit.eval_fanout, Fin.append_right,
    Circuit.eval_bundle, Equiv.symm_apply_apply, Circuit.eval_mapOutput, Function.comp_def]

theorem unmixedCircuit_gates_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (unmixedCircuit g N).gates ≤ payloadLength g N * (38+8*(width g N+1)) := by
  simp only [unmixedCircuit, Circuit.gates_fanout, Circuit.gates_select, Nat.zero_add,
    Circuit.gates_bundle, Circuit.gates_mapOutput]
  calc
    _ ≤ ∑ _ : Fin (payloadLength g N), (38+8*(width g N+1)) := by
      apply Finset.sum_le_sum
      intro _ _
      exact unmixedWord_gates_le g N _ _
    _ = _ := by simp

end NuSeal.CompilerFwdCircuit
