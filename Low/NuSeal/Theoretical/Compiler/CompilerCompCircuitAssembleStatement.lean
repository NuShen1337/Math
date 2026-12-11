import Theoretical.Compiler.CompilerCompCircuitAssembleStatementFormat
import Theoretical.Compiler.CompilerCompCircuitOriginalLayoutStatement

-- Lean 4.35 compatibility for the existing circuit input/output width aliases.
set_option backward.isDefEq.respectTransparency false

/-!
# Exact padded public KE statement from one fixed evaluator-graph circuit

Every output bit equals CompiledPublicStatement.statement: public headers,
canonical G/t, their original scalar order, exact field widths and zero padding.
Only descriptor bits and the original compiler tape are ordinary inputs.
-/
noncomputable section
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler RingEncoding

abbrev statementLayout {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :=
  CompiledPublicStatement.fixedLayout g N

def statementSourceWire {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (out : Fin (CompilerCompStatementFormat.sourceLength (statementLayout g N) ((commonShape g N).w+1))) :
    Fin (commonShape g N).outputBits :=
  let fb : Fin ((statementLayout g N).rows*((statementLayout g N).coefficients+1)) ×
      Fin ((commonShape g N).w+1) := finProdFinEquiv.symm out
  let ij : Fin (statementLayout g N).rows × Fin ((statementLayout g N).coefficients+1) :=
    finProdFinEquiv.symm fb.1
  let ik := (parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm ij.1
  let col : Fin ((commonShape g N).scalarColumns+1) :=
    Fin.lastCases (Fin.last (commonShape g N).scalarColumns)
      (fun j => (finProdFinEquiv ((parameterScalarColumnLayout
        ((commonProgram g).compilerParameters N)).symm j)).castSucc) ij.2
  finProdFinEquiv (field (commonShape g N) ik.1 ik.2 col, fb.2)

/-- Static index rewiring converts numeric scalar indices into the exact KE layout. -/
def statementSourceCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (commonInputLength g N)
      (CompilerCompStatementFormat.sourceLength (statementLayout g N) ((commonShape g N).w+1)) :=
  (commonCompiledCircuit g N).mapOutput (statementSourceWire g N)

/-- Every source word equals the original typed statement's canonical residue. -/
theorem statementSourceCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    (statementSourceCircuit g N).eval (Fin.append code tape) =
      CompilerCompStatementFormat.sourceBits (statementLayout g N) ((commonShape g N).w+1)
        (commonTypedStatement g N code tape) := by
  funext out
  obtain ⟨⟨f,b⟩,rfl⟩ := finProdFinEquiv.surjective out
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective f
  simp only [statementSourceCircuit, Circuit.eval_mapOutput, Function.comp_def, statementSourceWire,
    CompilerCompStatementFormat.sourceBits, Equiv.symm_apply_apply]
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simp only [Fin.lastCases_last, CompilerCompStatementFormat.sourceValues]
    rw [commonTypedStatement_target_residue]
    have he := KEStatementEncoding.encodeNat_decodeNat (fun b =>
      (commonCompiledCircuit g N).eval (Fin.append code tape)
        (finProdFinEquiv (field (commonShape g N)
          ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i).1
          ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i).2
          (Fin.last (commonShape g N).scalarColumns),b)))
    rw [KEStatementEncoding.decodeNat_eq_wordValue, commonTypedStatement_target_word] at he
    exact (congrFun he b).symm
  · simp only [Fin.lastCases_castSucc, CompilerCompStatementFormat.sourceValues]
    rw [commonTypedStatement_matrix_residue]
    have he := KEStatementEncoding.encodeNat_decodeNat (fun b =>
      (commonCompiledCircuit g N).eval (Fin.append code tape)
        (finProdFinEquiv (field (commonShape g N)
          ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i).1
          ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i).2
          (finProdFinEquiv ((parameterScalarColumnLayout
            ((commonProgram g).compilerParameters N)).symm col)).castSucc,b)))
    rw [KEStatementEncoding.decodeNat_eq_wordValue, commonTypedStatement_matrix_word] at he
    exact (congrFun he b).symm

/-- Complete Comp emits exact ξ, including static headers and every padding bit. -/
def statementCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    Circuit (commonInputLength g N) (CompiledPublicStatement.fixedKappa g N repeatedPayload) :=
  ((KESelectorCircuit.constants (commonSeed g N)).fanout (statementSourceCircuit g N)).comp
    (CompilerCompStatementFormat.circuit (statementLayout g N) ((commonShape g N).w+1)
      (CompiledPublicStatement.fixedKappa g N repeatedPayload))

theorem statementCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    (statementCircuit g N repeatedPayload).eval (Fin.append code tape) =
      CompiledPublicStatement.statement g N repeatedPayload code tape := by
  simp only [statementCircuit, Circuit.eval_comp, Circuit.eval_fanout,
    KESelectorCircuit.constants_eval, statementSourceCircuit_eval]
  change (CompilerCompStatementFormat.circuit _ _ _).eval
    (CompilerCompStatementFormat.packedInput (CompilerCompStatementFormat.sourceBits _ _ _)) = _
  rw [CompilerCompStatementFormat.circuit_eval]
  · exact commonTypedStatement_encode_original g N repeatedPayload code tape
  · apply CompilerCompStatementFormat.sourceValues_lt
    · exact lt_trans Nat.zero_lt_one (((commonProgram g).generatedModulusFact N).out)
    · exact (generated_wordWidth_fit (commonProgram g) N).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

/-- Formatting adds exactly three constant-generation NAND gates; all headers,
field permutations, resizing, and padding are fixed wire selections. -/
@[simp] theorem statementCircuit_gates {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    (statementCircuit g N repeatedPayload).gates = 3+(commonCompiledCircuit g N).gates := by
  simp [statementCircuit, statementSourceCircuit]

def statementGateBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  3+commonCompiledGateBound g N

theorem statementCircuit_gates_le {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    (statementCircuit g N repeatedPayload).gates ≤ statementGateBound g N := by
  rw [statementCircuit_gates]
  exact Nat.add_le_add_left (commonCompiledCircuit_gates_le g N) 3

/-- The original raw verifier consumes the actual constructed ξ on every witness. -/
theorem statementCircuit_rawR_KE {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ω : CompiledPublicData.Witness g N) :
    KEStatementEncoding.rawR_KE (CompiledPublicStatement.fixedLayout g N)
      ((statementCircuit g N repeatedPayload).eval (Fin.append code tape)) ω =
        CompiledPublicData.verify g N code tape ω := by
  rw [statementCircuit_eval]
  exact CompiledPublicStatement.rawVerify_eq g N repeatedPayload code tape ω

end NuSeal.CompilerCompAssembly
