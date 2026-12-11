import Theoretical.Compiler.CompilerCompCircuitAssembleScalar

set_option backward.isDefEq.respectTransparency false

/-!
# One complete NAND compiler for a fixed evaluator graph and public index

Descriptor pins and the full original tape are ordinary input. The composed
DAG constructs the augmented coefficient array, performs chronological shears,
sorts/signs matrix columns using actual tag ranks, and emits every scalar
matrix/target word. The circuit is fixed before any descriptor is sampled.
-/
noncomputable section
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler CompilerMixing RingEncoding

def commonShape {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Shape where
  base := commonInputLength g N+2
  rows := ((commonProgram g).compilerParameters N).k
  columns := ((commonProgram g).compilerParameters N).width
  w := (commonProgram g).wordWidth N
  tagWidth := (commonProgram g).tagWidth N
  q := ((commonProgram g).compilerParameters N).q

instance commonShapeFact {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Fact (1 < (commonShape g N).q) := (commonProgram g).generatedModulusFact N

def commonPlan {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Plan (commonShape g N) where
  seed := (commonSeed g N).castAdd 2
  zero := KESelectorCircuit.zero (commonInputLength g N)
  one := KESelectorCircuit.one (commonInputLength g N)
  tags := fun j b => ((CompilerTagCircuit.tapeTagSlots
    ((commonProgram g).compilerParameters N).identityRows ((commonProgram g).compilerParameters N).fillerColumns
    ((commonProgram g).compilerParameters N).k ((commonProgram g).compilerParameters N).width
    ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) j b).natAdd s).castAdd 2
  signs := fun j => ((CompilerTagCircuit.tapeSeed
    ((commonProgram g).compilerParameters N).identityRows ((commonProgram g).compilerParameters N).fillerColumns
    ((commonProgram g).compilerParameters N).k ((commonProgram g).compilerParameters N).width
    ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) j).natAdd s).castAdd 2

def commonRowState {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) : State (commonShape g N) :=
  fun c b => (commonRowCircuit g N).eval x (finProdFinEquiv (c,b))

/-- Keep raw bits beside the computed row array; constants are generated internally. -/
def commonFrameCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (commonInputLength g N) (commonShape g N).inputs :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants (commonSeed g N))).fanout (commonRowCircuit g N)

theorem commonFrameCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) :
    (commonFrameCircuit g N).eval x = input (commonShape g N) (KESelectorCircuit.pinned x) (commonRowState g N x) := by
  simp only [commonFrameCircuit, Circuit.eval_fanout, Circuit.eval_select,
    KESelectorCircuit.constants_eval, Function.comp_id]
  change Fin.append (KESelectorCircuit.pinned x) ((commonRowCircuit g N).eval x) =
    frame (KESelectorCircuit.pinned x)
      (fun c b => (commonRowCircuit g N).eval x (finProdFinEquiv (c,b)))
  funext i
  refine Fin.addCases (fun j => ?_) (fun b => ?_) i
  · change Fin.append _ _ (j.castAdd _) = Fin.append _ _ (j.castAdd _)
    rw [Fin.append_left, Fin.append_left]
  · change Fin.append _ _ (b.natAdd _) = Fin.append _ _ (b.natAdd _)
    rw [Fin.append_right, Fin.append_right]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

def commonCompiledCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (commonInputLength g N) (commonShape g N).outputBits :=
  (commonFrameCircuit g N).comp (finalStage (commonShape g N) (commonPlan g N))

/-- Original row shears applied to the internally constructed augmented quotient matrix. -/
def commonRowMixed {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    Matrix (Fin (commonShape g N).rows) (Fin ((commonShape g N).columns+1)) (Rq (commonShape g N).q 256) :=
  applyRowShears ((commonRowOps g N).map (fun u => u.step
    (Rq (commonShape g N).q 256) (KESelectorCircuit.pinned (Fin.append code tape))))
      (commonUnmixed g N code tape)

/-- Sorted signed matrix, with its row-mixed target kept in the final column. -/
def commonMixed {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    Matrix (Fin (commonShape g N).rows) (Fin ((commonShape g N).columns+1)) (Rq (commonShape g N).q 256) :=
  signedAugmented (commonShape g N) (commonPlan g N) (KESelectorCircuit.pinned (Fin.append code tape))
    (commonRowMixed g N code tape)

def commonOutputBits {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    Fin (commonShape g N).outputBits → Bool := scalarBits (commonShape g N) (commonMixed g N code tape)

theorem commonRowState_lt {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) (c : Fin (commonShape g N).cells) :
    wordValue (commonRowState g N x c) < (commonShape g N).q := by
  exact constructionCircuit_lt (commonSeed g N) ((commonProgram g).wordWidth N)
    ((commonProgram g).compilerParameters N).q (commonInitialCell g N)
    (rowBatches (commonPayload g N) (commonRowOps g N)) x
    (lt_trans Nat.zero_lt_one (((commonProgram g).generatedModulusFact N).out))
    (generated_wordWidth_fit _ _) c

theorem commonRowState_coefficient {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) (j : Fin ((commonShape g N).columns+1)) (k : Fin 256) :
    (wordValue (commonRowState g N (Fin.append code tape) (cell (commonShape g N) i j k)) :
      ZMod (commonShape g N).q) = coeffEquiv (by decide) (commonRowMixed g N code tape i j) k := by
  unfold commonRowState cell commonRowMixed
  exact commonRowCircuit_coefficient g N code tape i j k

/-- Single fixed-g,N DAG computes all scalar G/t bits for every dynamic code/tape. -/
theorem commonCompiledCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    (commonCompiledCircuit g N).eval (Fin.append code tape) = commonOutputBits g N code tape := by
  rw [commonCompiledCircuit, Circuit.eval_comp, commonFrameCircuit_eval]
  exact finalStage_eval (commonShape g N) (commonPlan g N) _ _
    (KESelectorCircuit.pinned_zero _) (KESelectorCircuit.pinned_one _) (generated_wordWidth_fit _ _)
    (commonRowState_lt g N _) (commonRowMixed g N code tape) (commonRowState_coefficient g N code tape)

/-- Word-level statement exposes exact canonical scalar integer representatives. -/
theorem commonCompiledCircuit_value {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) (k : Fin 256)
    (j : Fin ((commonShape g N).scalarColumns+1)) :
    wordValue (fun b => (commonCompiledCircuit g N).eval (Fin.append code tape)
      (finProdFinEquiv (field (commonShape g N) i k j,b))) =
      scalarValue (commonShape g N) (commonMixed g N code tape) i k j := by
  rw [commonCompiledCircuit, Circuit.eval_comp, commonFrameCircuit_eval]
  exact finalStage_value (commonShape g N) (commonPlan g N) _ _
    (KESelectorCircuit.pinned_zero _) (KESelectorCircuit.pinned_one _) (generated_wordWidth_fit _ _)
    (commonRowState_lt g N _) (commonRowMixed g N code tape) (commonRowState_coefficient g N code tape) i k j

def commonCompiledGateBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  3+constructionGateBound (commonCells g N) ((commonProgram g).wordWidth N)
    ((commonProgram g).wordWidth N) ((commonProgram g).compilerParameters N).k + finalGateBound (commonShape g N)

theorem commonCompiledCircuit_gates_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (commonCompiledCircuit g N).gates ≤ commonCompiledGateBound g N := by
  simp only [commonCompiledCircuit, Circuit.gates_comp, commonFrameCircuit, Circuit.gates_fanout,
    Circuit.gates_select, KESelectorCircuit.constants_gates, Nat.zero_add]
  have hr := commonRowCircuit_gates_le g N
  have hf := finalStage_gates_le (commonShape g N) (commonPlan g N)
  unfold commonCompiledGateBound
  omega

end NuSeal.CompilerCompAssembly
