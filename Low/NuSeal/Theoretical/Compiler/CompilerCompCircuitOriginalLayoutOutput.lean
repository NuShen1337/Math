import Theoretical.Compiler.CompilerCompCircuitOriginalLayout
import Theoretical.Compiler.CompilerCompCircuitAssembleCommon

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Exact original raw and statement outputs of the complete common NAND DAG. -/
noncomputable section
namespace NuSeal.CompilerCompCircuit
open Compiler CompilerMatrix RingEncoding NandArithmetic CompilerMixing
open CompilerCompAssembly

theorem commonPlan_permutation {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    permutation (commonShape g N) (commonPlan g N) (KESelectorCircuit.pinned (Fin.append code tape)) =
      parameterPermutation ((commonProgram g).compilerParameters N) (List.ofFn tape) := by
  unfold permutation
  have ht : (fun j => wordValue
      (KESelectorCircuit.pinned (Fin.append code tape) ∘ (commonPlan g N).tags j)) =
      fun j => wordValue (tape ∘ CompilerTagCircuit.tapeTagSlots
        ((commonProgram g).compilerParameters N).identityRows
        ((commonProgram g).compilerParameters N).fillerColumns
        ((commonProgram g).compilerParameters N).k ((commonProgram g).compilerParameters N).width
        ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) j) := by
    funext j
    congr 1
    funext b
    simp only [Function.comp_def, commonPlan, KESelectorCircuit.pinned_left, Fin.append_right]
  rw [ht]
  exact CompilerTagCircuit.tapeTagSlots_permutation _ _ _ _ _ _ tape

theorem commonPlan_signs {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (j : Fin ((commonProgram g).compilerParameters N).width) :
    KESelectorCircuit.pinned (Fin.append code tape) ((commonPlan g N).signs j) =
      parameterSigns ((commonProgram g).compilerParameters N) (List.ofFn tape) j := by
  simp only [commonPlan, KESelectorCircuit.pinned_left, Fin.append_right]
  unfold parameterSigns tapeSigns
  have h := (CompilerTagCircuit.tapeSeed
    ((commonProgram g).compilerParameters N).identityRows
    ((commonProgram g).compilerParameters N).fillerColumns
    ((commonProgram g).compilerParameters N).k ((commonProgram g).compilerParameters N).width
    ((commonProgram g).wordWidth N) ((commonProgram g).tagWidth N) j).isLt
  simp only [List.getElem?_ofFn]
  split
  · rfl
  · rename_i hn
    exact False.elim (hn h)

theorem commonAssembly_matrix {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin ((commonProgram g).compilerParameters N).k)
    (j : Fin ((commonProgram g).compilerParameters N).width) :
    CompilerCompAssembly.commonMixed g N code tape i j.castSucc = commonSignedMatrix g N code tape i j := by
  simp only [CompilerCompAssembly.commonMixed, signedAugmented, Fin.lastCases_castSucc,
    commonPlan_signs, commonPlan_permutation]
  rfl

theorem commonAssembly_target {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin ((commonProgram g).compilerParameters N).k) :
    CompilerCompAssembly.commonMixed g N code tape i (Fin.last ((commonProgram g).compilerParameters N).width) =
      commonTarget g N code tape i := by
  simp only [CompilerCompAssembly.commonMixed, signedAugmented, commonShape, Fin.lastCases_last]
  rfl

theorem commonScalarValue_matrix {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256)
    (jl : Fin ((commonProgram g).compilerParameters N).width × Fin 256) :
    (scalarValue (commonShape g N) (CompilerCompAssembly.commonMixed g N code tape) ik.1 ik.2
      (finProdFinEquiv jl).castSucc : Int) = commonScalarMatrix g N code tape ik jl := by
  simp only [scalarValue, commonShape, Fin.lastCases_castSucc, Equiv.symm_apply_apply, commonAssembly_matrix]
  rfl

theorem commonScalarValue_target {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256) :
    (scalarValue (commonShape g N) (CompilerCompAssembly.commonMixed g N code tape) ik.1 ik.2
      (Fin.last (commonShape g N).scalarColumns) : Int) = commonScalarTarget g N code tape ik := by
  simp only [scalarValue, commonShape, Fin.lastCases_last, commonAssembly_target]
  rfl

/-- The original scalar statement row at the same physical row/degree position. -/
def commonStatementRow {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (code : Fin s → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256) :
    Fin ((g.pinned code).compilerParameters N).n :=
  KEWitnessEncoding.scalarRowLayout (g.pinned code) N
    (((g.pinned code).generatedRowLayout N).symm (commonRowCast g N code ik.1), ik.2)

/-- The original scalar statement column at the same sorted-column/degree position. -/
def commonStatementColumn {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) (code : Fin s → Bool)
    (jl : Fin ((commonProgram g).compilerParameters N).width × Fin 256) :
    Fin ((g.pinned code).compilerParameters N).coefficientCount :=
  KEWitnessEncoding.scalarColumnLayout (g.pinned code) N
    (((g.pinned code).generatedColumnLayout N).symm (commonColumnCast g N code jl.1), jl.2)

theorem commonScalarMatrix_compilerStatement {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256)
    (jl : Fin ((commonProgram g).compilerParameters N).width × Fin 256) :
    commonScalarMatrix g N code tape ik jl =
      (KEWitnessEncoding.compilerStatement (g.pinned code) N (List.ofFn tape)).matrix
        (commonStatementRow g N code ik) (commonStatementColumn g N code jl) := by
  simp only [KEWitnessEncoding.compilerStatement, commonStatementRow, commonStatementColumn,
    Equiv.symm_apply_apply]
  exact commonScalarMatrix_original g N code tape ik jl

theorem commonScalarTarget_compilerStatement {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256) :
    commonScalarTarget g N code tape ik =
      (KEWitnessEncoding.compilerStatement (g.pinned code) N (List.ofFn tape)).target
        (commonStatementRow g N code ik) := by
  simp only [KEWitnessEncoding.compilerStatement, commonStatementRow, Equiv.symm_apply_apply]
  exact commonScalarTarget_original g N code tape ik

/-- Exact word of the literal original compiler statement matrix, for every
code and raw tape, produced by one descriptor-independent actual NAND DAG. -/
theorem commonCompiledCircuit_compilerStatement_matrix {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256)
    (jl : Fin ((commonProgram g).compilerParameters N).width × Fin 256) :
    (wordValue (fun b => (commonCompiledCircuit g N).eval (Fin.append code tape)
      (finProdFinEquiv (field (commonShape g N) ik.1 ik.2 (finProdFinEquiv jl).castSucc,b))) : Int) =
      (KEWitnessEncoding.compilerStatement (g.pinned code) N (List.ofFn tape)).matrix
        (commonStatementRow g N code ik) (commonStatementColumn g N code jl) := by
  rw [commonCompiledCircuit_value, commonScalarValue_matrix]
  exact commonScalarMatrix_compilerStatement g N code tape ik jl

/-- Exact word of every original target coefficient from that same fixed DAG. -/
theorem commonCompiledCircuit_compilerStatement_target {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256) :
    (wordValue (fun b => (commonCompiledCircuit g N).eval (Fin.append code tape)
      (finProdFinEquiv (field (commonShape g N) ik.1 ik.2 (Fin.last (commonShape g N).scalarColumns),b))) : Int) =
      (KEWitnessEncoding.compilerStatement (g.pinned code) N (List.ofFn tape)).target
        (commonStatementRow g N code ik) := by
  rw [commonCompiledCircuit_value, commonScalarValue_target]
  exact commonScalarTarget_compilerStatement g N code tape ik

end NuSeal.CompilerCompCircuit
