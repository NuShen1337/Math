import Theoretical.Compiler.CompilerCompCircuitTape
import Theoretical.Compiler.CompilerCompTM2Construction
import Theoretical.Compiler.CompilerTagCircuitTape

set_option backward.isDefEq.respectTransparency false

/-!
# One initial-and-row compiler chosen before the descriptor is sampled

The graph and N determine every circuit wire, constant, coefficient address,
and cyclic row stage. The only ordinary inputs are the descriptor bits followed
by the complete original public tape. Matrix/target coefficients are built
internally from fixed clause syntax, descriptor pin bits and original Z words.
The output is the row-mixed coefficient array before signed column sorting and
negacyclic scalar expansion; this file does not claim those remaining stages.
-/
noncomputable section
namespace NuSeal.CompilerCompCircuit
open Compiler CompilerMatrix RingEncoding NandArithmetic CompilerMixing

/-- A reference used only for the descriptor-independent types and parameters. -/
def commonProgram {s a m : Nat} (g : EvaluatorGraph s a m) := g.pinned (fun _ => false)

def commonInputLength {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  s + (commonProgram g).rawTapeLength N

def commonPayload {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  ((commonProgram g).compilerParameters N).width.add 1 * 256

def commonCells {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  ((commonProgram g).compilerParameters N).k * commonPayload g N

def ClauseSpec.relabel {V : Type*} {n m : Nat} (f : Fin n → Fin m) : ClauseSpec V n → ClauseSpec V m
  | .fixed c => .fixed c
  | .pin v bit => .pin v (f bit)

@[simp] theorem ClauseSpec.eval_relabel {V : Type*} {n m : Nat} (f : Fin n → Fin m)
    (c : ClauseSpec V n) (x : Fin m → Bool) : (c.relabel f).eval x = c.eval (x ∘ f) := by
  cases c <;> rfl

theorem descriptorSpecs_length {s a m : Nat} (g : EvaluatorGraph s a m) :
    (descriptorSpecs g).length = (commonProgram g).clauses.length := by
  have h := congrArg List.length (descriptorSpecs_eval g (fun _ => false))
  simpa only [List.length_map, commonProgram] using h

/-- Descriptor pin selectors occupy the prefix of the original ordinary input. -/
def commonSpecs {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (c : (commonProgram g).ClauseIndex) : ClauseSpec (Fin m) (commonInputLength g N+2) :=
  ((descriptorSpecs g).get (Fin.cast (descriptorSpecs_length g).symm c)).relabel
    (fun bit => (bit.castAdd ((commonProgram g).rawTapeLength N)).castAdd 2)

/-- Each Z coefficient selects its genuine row/column/degree tape word. -/
def commonZSlots {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (i : (commonProgram g).GeneratedIdentity N) (j : (commonProgram g).GeneratedFiller N)
    (k : Fin 256) (bit : Fin ((commonProgram g).wordWidth N)) : Fin (commonInputLength g N+2) :=
  ((tapeFillerSlot ((commonProgram g).compilerParameters N).identityRows
    ((commonProgram g).compilerParameters N).fillerColumns
    ((commonProgram g).compilerParameters N).k ((commonProgram g).compilerParameters N).width
    ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) i j k bit).natAdd s).castAdd 2

/-- Matrix columns followed by a target column, each with all 256 coefficients. -/
def commonInitialCell {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (cell : Fin (commonCells g N)) :
    InitialCell (commonInputLength g N+2) ((commonProgram g).wordWidth N) :=
  let rp : Fin (((commonProgram g).compilerParameters N).k) × Fin (commonPayload g N) :=
    finProdFinEquiv.symm cell
  let jd : Fin (((commonProgram g).compilerParameters N).width+1) × Fin 256 :=
    finProdFinEquiv.symm rp.2
  let row := ((commonProgram g).generatedRowLayout N).symm rp.1
  Fin.lastCases
    (targetCell (pinProfile ((commonProgram g).pinRemainder
      ((commonProgram g).compilerParameters N).radius)) row jd.2)
    (fun col => initialCell (commonSpecs g N) (commonZSlots g N) row
      (((commonProgram g).generatedColumnLayout N).symm col) jd.2) jd.1

/-- Original row scalar bits followed by one internally synthesized zero bit. -/
def commonRowScalar {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (i : Fin (((commonProgram g).compilerParameters N).k)) :
    Fin ((commonProgram g).wordWidth N+1) → Fin (commonInputLength g N+2) :=
  Fin.lastCases (KESelectorCircuit.zero (commonInputLength g N))
    (fun bit => ((tapeRowSlot ((commonProgram g).compilerParameters N).identityRows
      ((commonProgram g).compilerParameters N).fillerColumns
      ((commonProgram g).compilerParameters N).k ((commonProgram g).compilerParameters N).width
      ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) i bit).natAdd s).castAdd 2)

def commonRowOps {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    List (RowOp (commonInputLength g N+2) (((commonProgram g).compilerParameters N).k)
      ((commonProgram g).wordWidth N)) :=
  List.ofFn (fun i =>
    { target := i
      source := cyclicNext ((commonProgram g).generated_rows_gt_one N) i
      scalar := commonRowScalar g N i
      distinct := cyclicNext_ne ((commonProgram g).generated_rows_gt_one N) i })

@[simp] theorem commonRowOps_length {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (commonRowOps g N).length = ((commonProgram g).compilerParameters N).k := by simp [commonRowOps]

/-- A sign bit already in the actual public tape supplies the unrestricted seed. -/
def commonSeed {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Fin (commonInputLength g N) :=
  (CompilerTagCircuit.tapeSeed ((commonProgram g).compilerParameters N).identityRows
    ((commonProgram g).compilerParameters N).fillerColumns
    ((commonProgram g).compilerParameters N).k ((commonProgram g).compilerParameters N).width
    ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N)
    ((commonProgram g).generatedColumnLayout N
      (.inl (.inl (.inl (g.program.inputWire (zeroSlot s a))))))).natAdd s

/-- Exactly one circuit per evaluator graph and public index, independent of code. -/
def commonRowCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (commonInputLength g N) (commonCells g N*((commonProgram g).wordWidth N+1)) :=
  constructionCircuit (commonSeed g N) ((commonProgram g).wordWidth N)
    ((commonProgram g).compilerParameters N).q (commonInitialCell g N)
    (rowBatches (commonPayload g N) (commonRowOps g N))

/-- Transparent initial-and-row output function for the same ordinary input. -/
def commonRowBits {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) :
    Fin (commonCells g N*((commonProgram g).wordWidth N+1)) → Bool :=
  constructionBits ((commonProgram g).wordWidth N) ((commonProgram g).compilerParameters N).q
    (commonInitialCell g N) (rowBatches (commonPayload g N) (commonRowOps g N)) x

theorem generated_wordWidth_fit {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    (p.compilerParameters N).q ≤ 2^(p.wordWidth N) := by
  exact (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold PinnedProgram.wordWidth; omega))

theorem commonRowCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) :
    (commonRowCircuit g N).eval x = commonRowBits g N x := by
  exact constructionCircuit_eval _ _ _ _ _ x
    (lt_trans Nat.zero_lt_one ((commonProgram g).generatedModulusFact N).out) (generated_wordWidth_fit _ _)

/-- The explicit ordinary input is code followed by the unmodified public tape. -/
theorem commonRowCircuit_code_tape {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    (commonRowCircuit g N).eval (Fin.append code tape) = commonRowBits g N (Fin.append code tape) :=
  commonRowCircuit_eval g N _

theorem commonRowCircuit_gates_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (commonRowCircuit g N).gates ≤
      constructionGateBound (commonCells g N) ((commonProgram g).wordWidth N)
        ((commonProgram g).wordWidth N) ((commonProgram g).compilerParameters N).k := by
  simpa only [commonRowCircuit, rowBatches, commonRowOps, List.length_map, List.length_ofFn] using
    constructionCircuit_gates_le (commonSeed g N) ((commonProgram g).wordWidth N)
      ((commonProgram g).compilerParameters N).q (commonInitialCell g N)
      (rowBatches (commonPayload g N) (commonRowOps g N))

/-- The finite clause index cast changes no original clause position. -/
theorem commonClauseLength {s a m : Nat} (g : EvaluatorGraph s a m) (code : Fin s → Bool) :
    (commonProgram g).clauses.length = (g.pinned code).clauses.length := by
  rw [commonProgram, g.common_clause_count, g.common_clause_count]

/-- The common clause syntax reads descriptor bits only from the code prefix. -/
theorem commonSpecs_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (c : (commonProgram g).ClauseIndex) :
    (commonSpecs g N c).eval (KESelectorCircuit.pinned (Fin.append code tape)) =
      ((descriptorSpecs g).get (Fin.cast (descriptorSpecs_length g).symm c)).eval code := by
  rw [commonSpecs, ClauseSpec.eval_relabel]
  congr 1
  funext bit
  simp only [Function.comp_def, KESelectorCircuit.pinned_left, Fin.append_left]

/-- In particular, these are the original dynamic descriptor clauses, in order. -/
theorem commonSpecs_original {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (c : (commonProgram g).ClauseIndex) :
    (commonSpecs g N c).eval (KESelectorCircuit.pinned (Fin.append code tape)) =
      (g.pinned code).clauseTable (Fin.cast (commonClauseLength g code) c) := by
  rw [commonSpecs_eval]
  simp only [PinnedProgram.clauseTable, List.get_eq_getElem, Fin.val_cast]
  simp only [← descriptorSpecs_eval g code, List.getElem_map]

/-- Original scalar words survive both the code prefix and generated constants. -/
theorem commonRowScalar_value {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (((commonProgram g).compilerParameters N).k)) :
    wordValue (KESelectorCircuit.pinned (Fin.append code tape) ∘ commonRowScalar g N i) =
      readWord (List.ofFn tape) (rowWordOffset ((commonProgram g).compilerParameters N).identityRows
        ((commonProgram g).compilerParameters N).fillerColumns ((commonProgram g).wordWidth N) i.val)
        ((commonProgram g).wordWidth N) := by
  have hz : KESelectorCircuit.pinned (Fin.append code tape)
      (KESelectorCircuit.zero (commonInputLength g N)) = false := KESelectorCircuit.pinned_zero _
  rw [wordValue_last]
  simp only [Function.comp_def, commonRowScalar, Fin.lastCases_castSucc, Fin.lastCases_last,
    KESelectorCircuit.pinned_left, Fin.append_right,
    hz, bitValue]
  exact tapeRowSlot_value _ _ _ _ _ _ tape i

/-- Raw filler quotient values are the original RawZ, with no matrix input. -/
theorem commonZSlots_rawZ {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    inputZ (q := ((commonProgram g).compilerParameters N).q) (by decide) (commonZSlots g N)
      (KESelectorCircuit.pinned (Fin.append code tape)) = (commonProgram g).rawZ N (List.ofFn tape) := by
  rw [← generated_inputZ_eq]
  unfold inputZ
  funext i j
  congr 1
  funext k
  congr 2
  funext bit
  simp only [Function.comp_def, commonZSlots, KESelectorCircuit.pinned_left, Fin.append_right]

/-- The common circuit's row source is the original raw chronological schedule. -/
theorem commonRowOps_rawSteps {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    (commonProgram g).rawRowSteps N (List.ofFn tape) =
      (commonRowOps g N).map (fun u => reindexStep ((commonProgram g).generatedRowLayout N).symm
        (u.step (Rq ((commonProgram g).compilerParameters N).q 256)
          (KESelectorCircuit.pinned (Fin.append code tape)))) := by
  unfold PinnedProgram.rawRowSteps commonRowOps
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, RowOp.step, reindexStep, commonRowScalar_value]

/-- Original dynamic clause contents, transported only by their unchanged indices. -/
def commonClauseTable {s a m : Nat} (g : EvaluatorGraph s a m) (code : Fin s → Bool)
    (c : (commonProgram g).ClauseIndex) : Clause (Fin m) :=
  (g.pinned code).clauseTable (Fin.cast (commonClauseLength g code) c)

/-- The actual initial quotient matrix, augmented by its actual target column,
expressed in the fixed descriptor-independent generated layouts. -/
def commonUnmixed {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (code : Fin s → Bool)
    (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    Matrix (Fin (((commonProgram g).compilerParameters N).k))
      (Fin (((commonProgram g).compilerParameters N).width+1))
      (Rq ((commonProgram g).compilerParameters N).q 256) :=
  fun i => Fin.lastCases
    (unmixedTarget (pinProfile ((commonProgram g).pinRemainder
      ((commonProgram g).compilerParameters N).radius))
      (((commonProgram g).generatedRowLayout N).symm i))
    (fun j => unmixedMatrix (commonClauseTable g code) ((commonProgram g).rawZ N (List.ofFn tape))
      (((commonProgram g).generatedRowLayout N).symm i)
      (((commonProgram g).generatedColumnLayout N).symm j))

/-- Every actual initial coefficient is constructed from the ordinary input. -/
theorem commonInitialCell_coefficient {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (((commonProgram g).compilerParameters N).k))
    (j : Fin (((commonProgram g).compilerParameters N).width+1)) (k : Fin 256) :
    (commonInitialCell g N (finProdFinEquiv (i, finProdFinEquiv (j,k)))).value
      ((commonProgram g).compilerParameters N).q (KESelectorCircuit.pinned (Fin.append code tape)) =
      coeffEquiv (by decide) (commonUnmixed g N code tape i j) k := by
  simp only [commonInitialCell, Equiv.symm_apply_apply]
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simp only [Fin.lastCases_last, commonUnmixed]
    exact targetCell_coefficient (by decide) _ _ _ _
  · simp only [Fin.lastCases_castSucc, commonUnmixed]
    rw [initialCell_coefficient (by decide), commonZSlots_rawZ]
    have hc : (fun c => (commonSpecs g N c).eval (KESelectorCircuit.pinned (Fin.append code tape))) =
        commonClauseTable g code := by
      funext c
      exact commonSpecs_original g N code tape c
    rw [hc]

/-- Taking a payload column commutes with every chronological row update. -/
theorem applyRowShears_column {R I J : Type*} [Ring R] [DecidableEq I]
    (steps : List (RowShearStep R I)) (A : Matrix I J R) (j : J) :
    (fun i => applyRowShears steps A i j) = applyRowShears steps (fun i => A i j) := by
  induction steps generalizing A with
  | nil => rfl
  | cons u us ih =>
    simp only [applyRowShears]
    rw [ih]
    apply congrArg (applyRowShears us)
    funext i
    by_cases hi : i = u.target <;> simp [rowShear, hi]

/-- The common circuit constructs and mixes the genuine coefficient array of
the actual dynamic-clause / raw-Z matrix and target, before column signing. -/
theorem commonRowCircuit_coefficient {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (((commonProgram g).compilerParameters N).k))
    (j : Fin (((commonProgram g).compilerParameters N).width+1)) (k : Fin 256) :
    (wordValue (fun b => (commonRowCircuit g N).eval (Fin.append code tape)
      (finProdFinEquiv (finProdFinEquiv (i, finProdFinEquiv (j,k)), b))) :
        ZMod ((commonProgram g).compilerParameters N).q) =
      coeffEquiv (by decide)
        (applyRowShears ((commonRowOps g N).map (fun u => u.step
          (Rq ((commonProgram g).compilerParameters N).q 256)
          (KESelectorCircuit.pinned (Fin.append code tape)))) (commonUnmixed g N code tape) i j) k := by
  have hq : 0 < ((commonProgram g).compilerParameters N).q :=
    lt_trans Nat.zero_lt_one (((commonProgram g).generatedModulusFact N).out)
  have hc := constructionCircuit_rows (commonSeed g N) ((commonProgram g).wordWidth N)
    ((commonProgram g).compilerParameters N).q (commonInitialCell g N) (commonRowOps g N)
    (Fin.append code tape) hq (generated_wordWidth_fit _ _)
  have he := congrFun (congrFun hc i) (finProdFinEquiv (j,k))
  have hcol := congrFun (applyRowShears_column
    ((commonRowOps g N).map (fun u => u.step (ZMod ((commonProgram g).compilerParameters N).q)
      (KESelectorCircuit.pinned (Fin.append code tape))))
    (fun i p => (commonInitialCell g N (finProdFinEquiv (i,p))).value
      ((commonProgram g).compilerParameters N).q (KESelectorCircuit.pinned (Fin.append code tape)))
    (finProdFinEquiv (j,k))) i
  rw [hcol] at he
  have hi : (fun i => (commonInitialCell g N (finProdFinEquiv (i, finProdFinEquiv (j,k)))).value
      ((commonProgram g).compilerParameters N).q (KESelectorCircuit.pinned (Fin.append code tape))) =
      fun i => coeffEquiv (by decide) (commonUnmixed g N code tape i j) k := by
    funext row
    exact commonInitialCell_coefficient g N code tape row j k
  rw [hi] at he
  have hf := congrFun (applyRowShears_coefficient (by decide) (commonRowOps g N)
    (KESelectorCircuit.pinned (Fin.append code tape)) (commonUnmixed g N code tape) j k) i
  exact he.trans hf.symm

end NuSeal.CompilerCompCircuit
