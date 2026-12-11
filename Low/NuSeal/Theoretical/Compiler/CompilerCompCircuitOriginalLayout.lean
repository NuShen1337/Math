import Theoretical.Compiler.CompilerCompCircuitCommon
import Theoretical.Primitives.KEWitnessEncoding

/-! Original generated layouts for the common descriptor-independent constructor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.CompilerCompCircuit
open Compiler CompilerMatrix RingEncoding NandArithmetic CompilerMixing

def originalUnmixed {n m : Nat} (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    Matrix (Fin (p.compilerParameters N).k) (Fin ((p.compilerParameters N).width+1))
      (Rq (p.compilerParameters N).q 256) :=
  fun i => Fin.lastCases
    (unmixedTarget (pinProfile (p.pinRemainder (p.compilerParameters N).radius))
      ((p.generatedRowLayout N).symm i))
    (fun j => unmixedMatrix p.clauseTable (p.rawZ N bits)
      ((p.generatedRowLayout N).symm i) ((p.generatedColumnLayout N).symm j))

/-- The explicit original layouts depend only on numeric graph counts. -/
def parameterVariableLayout (p : Parameters) :
    ExtendedVar (Fin p.v) (Fin p.c) ≃ Fin p.t :=
  ((Equiv.sumCongr (Equiv.refl (Fin p.v))
    ((Equiv.prodCongr (Equiv.refl (Fin p.c)) boolFinTwo).trans finProdFinEquiv)).trans
      finSumFinEquiv).trans (finCongr (by unfold Parameters.t; omega))

def parameterRowLayout (p : Parameters) :
    (CoreRow (ExtendedVar (Fin p.v) (Fin p.c)) (Fin p.c) (Fin p.pinCount) ⊕
      Fin p.identityRows) ≃ Fin p.k :=
  ((Equiv.sumCongr
    ((Equiv.sumCongr (parameterVariableLayout p) finSumFinEquiv).trans finSumFinEquiv)
    (Equiv.refl (Fin p.identityRows))).trans finSumFinEquiv).trans
      (finCongr (by have h := parameter_row_dimension p; unfold Parameters.coreRows at h; omega))

def parameterColumnLayout (p : Parameters) :
    FullColumn (ExtendedVar (Fin p.v) (Fin p.c)) (Fin p.pinCount)
      (Fin p.identityRows ⊕ Fin p.fillerColumns) ≃ Fin p.width :=
  ((Equiv.sumCongr
    ((Equiv.sumCongr (parameterVariableLayout p)
      ((Equiv.sumCongr (parameterVariableLayout p) (Equiv.refl (Fin p.pinCount))).trans finSumFinEquiv)).trans
        finSumFinEquiv) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by have h := parameter_column_dimension p; unfold Parameters.coreColumns at h; omega))

instance parameterModulusFact (p : Parameters) : Fact (1 < p.q) :=
  ⟨by have h := (parameter_noWrap p).2; omega⟩

def parameterRawZ (p : Parameters) (bits : List Bool) :
    Matrix (Fin p.identityRows) (Fin p.fillerColumns) (Rq p.q 256) :=
  fun i j => encode (by decide) (fun k =>
    (readWord bits (fillerWordOffset p.fillerColumns
      (Nat.clog 2 p.q + 2*p.n) i.val j.val k.val) (Nat.clog 2 p.q + 2*p.n) : Int))

def parameterUnmixed (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v))
    (bits : List Bool) : Matrix (Fin p.k) (Fin (p.width+1)) (Rq p.q 256) :=
  fun i => Fin.lastCases
    (unmixedTarget (pinProfile p.remainder) ((parameterRowLayout p).symm i))
    (fun j => unmixedMatrix clauses (parameterRawZ p bits)
      ((parameterRowLayout p).symm i) ((parameterColumnLayout p).symm j))

theorem originalUnmixed_eq_parameter {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) :
    originalUnmixed p N bits = parameterUnmixed (p.compilerParameters N) p.clauseTable bits := rfl

theorem commonUnmixed_eq_parameter {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    commonUnmixed g N code tape = parameterUnmixed ((commonProgram g).compilerParameters N)
      (commonClauseTable g code) (List.ofFn tape) := rfl

theorem precompose_fin_cast_heq {c c' : Nat} (h : c = c') {V : Type*} (f : Fin c' → V) :
    HEq (fun i => f (Fin.cast h i)) f := by cases h; rfl

theorem parameterUnmixed_heq {p p' : Parameters} (h : p = p')
    (cs : Fin p.c → Clause (Fin p.v)) (cs' : Fin p'.c → Clause (Fin p'.v))
    (hc : HEq cs cs') (bits : List Bool) :
    HEq (parameterUnmixed p cs bits) (parameterUnmixed p' cs' bits) := by
  cases h
  cases hc
  rfl

theorem commonUnmixed_original_heq {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    HEq (commonUnmixed g N code tape) (originalUnmixed (g.pinned code) N (List.ofFn tape)) := by
  rw [commonUnmixed_eq_parameter, originalUnmixed_eq_parameter]
  apply parameterUnmixed_heq (g.parameters_code_independent (fun _ => false) code N)
  exact precompose_fin_cast_heq (commonClauseLength g code) _

/-- Reindexing rows commutes with a chronological list of elementary additions. -/
theorem applyRowShears_reindex {R I J M : Type*} [Ring R] [DecidableEq I] [DecidableEq J]
    [AddCommGroup M] [Module R M] (e : I ≃ J) (steps : List (RowShearStep R I))
    (A : I → M) :
    applyRowShears (steps.map (reindexStep e)) (A ∘ e.symm) =
      applyRowShears steps A ∘ e.symm := by
  induction steps generalizing A with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, applyRowShears]
    have hs : rowShear (reindexStep e u).target (reindexStep e u).source
        (reindexStep e u).coeff (A ∘ e.symm) =
        (rowShear u.target u.source u.coeff A) ∘ e.symm := by
      funext j
      simp only [rowShear, reindexStep, Function.comp_apply, Equiv.symm_apply_apply]
      by_cases h : j = e u.target
      · subst j; simp
      · have hn : e.symm j ≠ u.target := by
          intro he; apply h; simpa using congrArg e he
        simp [h, hn]
    rw [hs, ih]

theorem parameter_rows_gt_one (p : Parameters) : 1 < p.k := by
  have h := parameter_k_min p; omega

def parameterSteps (p : Parameters) (bits : List Bool) :
    List (RowShearStep (Rq p.q 256) (Fin p.k)) :=
  List.ofFn (fun i =>
    { target := i
      source := cyclicNext (parameter_rows_gt_one p) i
      coeff := (readWord bits (rowWordOffset p.identityRows p.fillerColumns
        (Nat.clog 2 p.q + 2*p.n) i.val) (Nat.clog 2 p.q + 2*p.n) : Rq p.q 256)
      distinct := cyclicNext_ne (parameter_rows_gt_one p) i })

theorem commonRowOps_eq_parameter {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    (commonRowOps g N).map (fun u => u.step (Rq ((commonProgram g).compilerParameters N).q 256)
      (KESelectorCircuit.pinned (Fin.append code tape))) =
      parameterSteps ((commonProgram g).compilerParameters N) (List.ofFn tape) := by
  unfold commonRowOps parameterSteps
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, RowOp.step, commonRowScalar_value]
  rfl

theorem rawRowSteps_eq_parameter {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) :
    p.rawRowSteps N bits = (parameterSteps (p.compilerParameters N) bits).map
      (reindexStep (p.generatedRowLayout N).symm) := by
  simp only [PinnedProgram.rawRowSteps, parameterSteps, List.map_ofFn]
  rfl

def parameterMixed (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v)) (bits : List Bool) :
    Matrix (Fin p.k) (Fin (p.width+1)) (Rq p.q 256) :=
  applyRowShears (parameterSteps p bits) (parameterUnmixed p clauses bits)

def commonMixed {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :=
  applyRowShears ((commonRowOps g N).map (fun u => u.step
    (Rq ((commonProgram g).compilerParameters N).q 256)
    (KESelectorCircuit.pinned (Fin.append code tape)))) (commonUnmixed g N code tape)

theorem commonMixed_eq_parameter {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    commonMixed g N code tape = parameterMixed ((commonProgram g).compilerParameters N)
      (commonClauseTable g code) (List.ofFn tape) := by
  rw [commonMixed, commonRowOps_eq_parameter, commonUnmixed_eq_parameter]
  rfl

theorem parameterMixed_matrix {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (i : Fin (p.compilerParameters N).k)
    (j : Fin (p.compilerParameters N).width) :
    parameterMixed (p.compilerParameters N) p.clauseTable bits i j.castSucc =
      applyRowShears (p.rawRowSteps N bits) (unmixedMatrix p.clauseTable (p.rawZ N bits))
        ((p.generatedRowLayout N).symm i) ((p.generatedColumnLayout N).symm j) := by
  rw [parameterMixed, ← originalUnmixed_eq_parameter p N bits]
  rw [congrFun (applyRowShears_column _ _ j.castSucc) i]
  have hr := congrFun (applyRowShears_reindex (p.generatedRowLayout N).symm
    (parameterSteps (p.compilerParameters N) bits)
    (fun row => unmixedMatrix p.clauseTable (p.rawZ N bits)
      ((p.generatedRowLayout N).symm row) ((p.generatedColumnLayout N).symm j)))
    ((p.generatedRowLayout N).symm i)
  rw [← rawRowSteps_eq_parameter] at hr
  simp only [Function.comp_def, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hr
  rw [congrFun (applyRowShears_column _ _ ((p.generatedColumnLayout N).symm j))
    ((p.generatedRowLayout N).symm i)]
  simpa only [originalUnmixed, Fin.lastCases_castSucc] using hr.symm

theorem parameterMixed_target {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (i : Fin (p.compilerParameters N).k) :
    parameterMixed (p.compilerParameters N) p.clauseTable bits i (Fin.last (p.compilerParameters N).width) =
      p.RawTarget N bits ((p.generatedRowLayout N).symm i) := by
  rw [parameterMixed, ← originalUnmixed_eq_parameter p N bits]
  rw [congrFun (applyRowShears_column _ _ (Fin.last _)) i]
  have hr := congrFun (applyRowShears_reindex (p.generatedRowLayout N).symm
    (parameterSteps (p.compilerParameters N) bits)
    (fun row => unmixedTarget (q := (p.compilerParameters N).q) (d := 256)
      (pinProfile (p.pinRemainder (p.compilerParameters N).radius))
      ((p.generatedRowLayout N).symm row))) ((p.generatedRowLayout N).symm i)
  rw [← rawRowSteps_eq_parameter] at hr
  simp only [Function.comp_def, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hr
  simpa only [originalUnmixed, Fin.lastCases_last, PinnedProgram.RawTarget,
    PinnedProgram.generatedTarget, PinnedProgram.publicTarget] using hr.symm

def parameterPermutation (p : Parameters) (bits : List Bool) : Equiv.Perm (Fin p.width) :=
  tapePermutation bits p.identityRows p.fillerColumns p.k p.width
    (Nat.clog 2 p.q + 2*p.n) (Nat.clog 2 (p.width+1) + 2*p.n)

def parameterSigns (p : Parameters) (bits : List Bool) : Fin p.width → Bool :=
  tapeSigns bits p.identityRows p.fillerColumns p.k p.width
    (Nat.clog 2 p.q + 2*p.n) (Nat.clog 2 (p.width+1) + 2*p.n)

/-- Signs are indexed by the sorted position, after forward permutation. -/
def parameterSignedMatrix (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v))
    (bits : List Bool) : Matrix (Fin p.k) (Fin p.width) (Rq p.q 256) :=
  fun i j => signAction (parameterSigns p bits j)
    (parameterMixed p clauses bits i ((parameterPermutation p bits j).castSucc))

theorem parameterSignedMatrix_original {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (i : Fin (p.compilerParameters N).k)
    (j : Fin (p.compilerParameters N).width) :
    parameterSignedMatrix (p.compilerParameters N) p.clauseTable bits i j =
      p.RawMatrix N bits ((p.generatedRowLayout N).symm i) ((p.generatedColumnLayout N).symm j) := by
  rw [parameterSignedMatrix, parameterMixed_matrix]
  simp only [PinnedProgram.RawMatrix, PinnedProgram.generatedMatrix, PinnedProgram.publicMatrix,
    mixedMatrix, signedColumns, PinnedProgram.rawPermutation, PinnedProgram.rawSigns,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

def commonSignedMatrix {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    Matrix (Fin ((commonProgram g).compilerParameters N).k)
      (Fin ((commonProgram g).compilerParameters N).width)
      (Rq ((commonProgram g).compilerParameters N).q 256) :=
  fun i j => signAction (parameterSigns ((commonProgram g).compilerParameters N) (List.ofFn tape) j)
    (commonMixed g N code tape i
      ((parameterPermutation ((commonProgram g).compilerParameters N) (List.ofFn tape) j).castSucc))

def commonTarget {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :=
  fun i => commonMixed g N code tape i (Fin.last ((commonProgram g).compilerParameters N).width)

theorem commonSignedMatrix_eq_parameter {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    commonSignedMatrix g N code tape = parameterSignedMatrix ((commonProgram g).compilerParameters N)
      (commonClauseTable g code) (List.ofFn tape) := by
  funext i j
  unfold commonSignedMatrix parameterSignedMatrix
  rw [commonMixed_eq_parameter]

theorem commonParameters_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) :
    (commonProgram g).compilerParameters N = (g.pinned code).compilerParameters N :=
  g.parameters_code_independent (fun _ => false) code N

def commonRowCast {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (code : Fin s → Bool) :
    Fin ((commonProgram g).compilerParameters N).k → Fin ((g.pinned code).compilerParameters N).k :=
  Fin.cast (congrArg Parameters.k (commonParameters_eq g N code))

def commonColumnCast {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (code : Fin s → Bool) :
    Fin ((commonProgram g).compilerParameters N).width → Fin ((g.pinned code).compilerParameters N).width :=
  Fin.cast (congrArg Parameters.width (commonParameters_eq g N code))

def parameterScalarMatrix (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v))
    (bits : List Bool) : Matrix (Fin p.k × Fin 256) (Fin p.width × Fin 256) Int :=
  CompilerExpansion.integerMatrix (by decide) (parameterSignedMatrix p clauses bits)

def parameterScalarTarget (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v))
    (bits : List Bool) : Fin p.k × Fin 256 → Int :=
  CompilerExpansion.integerTarget (by decide)
    (fun i => parameterMixed p clauses bits i (Fin.last p.width))

theorem parameterScalarMatrix_congr {p p' : Parameters} (h : p = p')
    (cs : Fin p.c → Clause (Fin p.v)) (cs' : Fin p'.c → Clause (Fin p'.v))
    (hc : HEq cs cs') (bits : List Bool) (ik : Fin p.k × Fin 256) (jl : Fin p.width × Fin 256) :
    parameterScalarMatrix p cs bits ik jl = parameterScalarMatrix p' cs' bits
      (Fin.cast (congrArg Parameters.k h) ik.1, ik.2)
      (Fin.cast (congrArg Parameters.width h) jl.1, jl.2) := by
  cases h; cases hc; rfl

theorem parameterScalarTarget_congr {p p' : Parameters} (h : p = p')
    (cs : Fin p.c → Clause (Fin p.v)) (cs' : Fin p'.c → Clause (Fin p'.v))
    (hc : HEq cs cs') (bits : List Bool) (ik : Fin p.k × Fin 256) :
    parameterScalarTarget p cs bits ik = parameterScalarTarget p' cs' bits
      (Fin.cast (congrArg Parameters.k h) ik.1, ik.2) := by
  cases h; cases hc; rfl

theorem parameterScalarMatrix_original {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (ik : Fin (p.compilerParameters N).k × Fin 256)
    (jl : Fin (p.compilerParameters N).width × Fin 256) :
    parameterScalarMatrix (p.compilerParameters N) p.clauseTable bits ik jl =
      p.RawScalarMatrix N bits (((p.generatedRowLayout N).symm ik.1), ik.2)
        (((p.generatedColumnLayout N).symm jl.1), jl.2) := by
  simp only [parameterScalarMatrix, CompilerExpansion.integerMatrix,
    CompilerExpansion.scalarMatrix, PinnedProgram.RawScalarMatrix, parameterSignedMatrix_original]

theorem parameterScalarTarget_original {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (ik : Fin (p.compilerParameters N).k × Fin 256) :
    parameterScalarTarget (p.compilerParameters N) p.clauseTable bits ik =
      p.RawScalarTarget N bits (((p.generatedRowLayout N).symm ik.1), ik.2) := by
  simp only [parameterScalarTarget, CompilerExpansion.integerTarget,
    CompilerExpansion.scalarTarget, PinnedProgram.RawScalarTarget, parameterMixed_target]

def commonScalarMatrix {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :=
  CompilerExpansion.integerMatrix (by decide) (commonSignedMatrix g N code tape)

def commonScalarTarget {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :=
  CompilerExpansion.integerTarget (by decide) (commonTarget g N code tape)

/-- Exact canonical integer entries of the literal original scalar matrix,
with unchanged row, column and degree positions and no semantic premise. -/
theorem commonScalarMatrix_original {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256)
    (jl : Fin ((commonProgram g).compilerParameters N).width × Fin 256) :
    commonScalarMatrix g N code tape ik jl = (g.pinned code).RawScalarMatrix N (List.ofFn tape)
      (((g.pinned code).generatedRowLayout N).symm (commonRowCast g N code ik.1), ik.2)
      (((g.pinned code).generatedColumnLayout N).symm (commonColumnCast g N code jl.1), jl.2) := by
  rw [commonScalarMatrix, commonSignedMatrix_eq_parameter]
  change parameterScalarMatrix _ _ _ _ _ = _
  exact (parameterScalarMatrix_congr (commonParameters_eq g N code) _ (g.pinned code).clauseTable
    (precompose_fin_cast_heq (commonClauseLength g code) _) (List.ofFn tape) ik jl).trans
    (parameterScalarMatrix_original (g.pinned code) N (List.ofFn tape) _ _)

/-- Exact canonical integer target, with every coefficient degree retained. -/
theorem commonScalarTarget_original {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256) :
    commonScalarTarget g N code tape ik = (g.pinned code).RawScalarTarget N (List.ofFn tape)
      (((g.pinned code).generatedRowLayout N).symm (commonRowCast g N code ik.1), ik.2) := by
  unfold commonScalarTarget commonTarget
  rw [commonMixed_eq_parameter]
  change parameterScalarTarget _ _ _ _ = _
  exact (parameterScalarTarget_congr (commonParameters_eq g N code) _ (g.pinned code).clauseTable
    (precompose_fin_cast_heq (commonClauseLength g code) _) (List.ofFn tape) ik).trans
    (parameterScalarTarget_original (g.pinned code) N (List.ofFn tape) _)

end NuSeal.CompilerCompCircuit
