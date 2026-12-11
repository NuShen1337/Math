import Theoretical.Compiler.CompilerCompCircuitOriginalLayoutOutput
import Theoretical.Compiler.CompiledPublicStatement

-- Preserve pre-4.35 definitional matching without expanding public dimensions.
set_option backward.isDefEq.respectTransparency false

/-! The fixed public KE layout, headers and padded canonical encoding. -/
noncomputable section
namespace NuSeal.CompilerCompCircuit
open Compiler RingEncoding CompilerCompAssembly

def parameterScalarRowLayout (p : Parameters) : (Fin p.k × Fin 256) ≃ Fin p.n :=
  finProdFinEquiv.trans (finCongr (by rw [Nat.mul_comm, ← parameter_dimension_identity]))

def parameterScalarColumnLayout (p : Parameters) : (Fin p.width × Fin 256) ≃ Fin p.coefficientCount :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

theorem scalarRowLayout_numeric {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (ik : Fin (p.compilerParameters N).k × Fin 256) :
    KEWitnessEncoding.scalarRowLayout p N (((p.generatedRowLayout N).symm ik.1), ik.2) =
      parameterScalarRowLayout (p.compilerParameters N) ik := by
  simp only [KEWitnessEncoding.scalarRowLayout, parameterScalarRowLayout, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.apply_symm_apply, Prod.mk.eta]

theorem scalarColumnLayout_numeric {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (jl : Fin (p.compilerParameters N).width × Fin 256) :
    KEWitnessEncoding.scalarColumnLayout p N (((p.generatedColumnLayout N).symm jl.1), jl.2) =
      parameterScalarColumnLayout (p.compilerParameters N) jl := by
  simp only [KEWitnessEncoding.scalarColumnLayout, parameterScalarColumnLayout, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.apply_symm_apply, Prod.mk.eta]

def parameterStatement (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v)) (bits : List Bool) :
    KEWitnessEncoding.Statement p.n p.coefficientCount where
  q := p.q
  radius := p.radius
  matrix := fun i j => parameterScalarMatrix p clauses bits
    ((parameterScalarRowLayout p).symm i) ((parameterScalarColumnLayout p).symm j)
  target := fun i => parameterScalarTarget p clauses bits ((parameterScalarRowLayout p).symm i)

theorem parameterStatement_original {n m : Nat} (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    parameterStatement (p.compilerParameters N) p.clauseTable bits =
      KEWitnessEncoding.compilerStatement p N bits := by
  unfold parameterStatement KEWitnessEncoding.compilerStatement
  congr 1
  · funext i j
    obtain ⟨ik, rfl⟩ := (parameterScalarRowLayout (p.compilerParameters N)).surjective i
    obtain ⟨jl, rfl⟩ := (parameterScalarColumnLayout (p.compilerParameters N)).surjective j
    simp only [Equiv.symm_apply_apply]
    rw [← scalarRowLayout_numeric p N ik, ← scalarColumnLayout_numeric p N jl]
    simp only [Equiv.symm_apply_apply]
    exact parameterScalarMatrix_original p N bits ik jl
  · funext i
    obtain ⟨ik, rfl⟩ := (parameterScalarRowLayout (p.compilerParameters N)).surjective i
    simp only [Equiv.symm_apply_apply]
    rw [← scalarRowLayout_numeric p N ik]
    simp only [Equiv.symm_apply_apply]
    exact parameterScalarTarget_original p N bits ik

/-- The typed fixed-layout statement built solely from internally constructed
common scalar entries and graph-dependent public header constants. -/
def commonTypedStatement {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    KEWitnessEncoding.Statement (CompiledPublicStatement.fixedLayout g N).rows
      (CompiledPublicStatement.fixedLayout g N).coefficients where
  q := ((commonProgram g).compilerParameters N).q
  radius := ((commonProgram g).compilerParameters N).radius
  matrix := fun i j => commonScalarMatrix g N code tape
    ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i)
    ((parameterScalarColumnLayout ((commonProgram g).compilerParameters N)).symm j)
  target := fun i => commonScalarTarget g N code tape
    ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i)

theorem commonTypedStatement_eq_parameter {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    commonTypedStatement g N code tape = parameterStatement ((commonProgram g).compilerParameters N)
      (commonClauseTable g code) (List.ofFn tape) := by
  unfold commonTypedStatement parameterStatement commonScalarMatrix commonScalarTarget commonTarget
  rw [commonSignedMatrix_eq_parameter, commonMixed_eq_parameter]
  rfl

def parameterStatementLayout (p : Parameters) : KEStatementEncoding.Layout :=
  ⟨p.n, p.coefficientCount, p.q, p.radius⟩

theorem parameterStatement_encode_congr {p p' : Parameters} (h : p = p')
    (cs : Fin p.c → Clause (Fin p.v)) (cs' : Fin p'.c → Clause (Fin p'.v))
    (hc : HEq cs cs') {kap kap' : Nat} (hk : kap = kap') (bits : List Bool) (i : Fin kap) :
    KEStatementEncoding.encode (parameterStatementLayout p) kap (parameterStatement p cs bits) i =
      KEStatementEncoding.encode (parameterStatementLayout p') kap' (parameterStatement p' cs' bits)
        (Fin.cast hk i) := by
  cases h; cases hc; cases hk; rfl

/-- Complete original ξ, including all five headers, exact original row-major
G and t entries, and every κ-padding bit. The only transports preserve indices. -/
theorem commonTypedStatement_encode_original {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    KEStatementEncoding.encode (CompiledPublicStatement.fixedLayout g N)
      (CompiledPublicStatement.fixedKappa g N repeatedPayload) (commonTypedStatement g N code tape) =
      CompiledPublicStatement.statement g N repeatedPayload code tape := by
  funext i
  rw [commonTypedStatement_eq_parameter]
  have h := parameterStatement_encode_congr (commonParameters_eq g N code) _ (g.pinned code).clauseTable
    (precompose_fin_cast_heq (commonClauseLength g code) _)
    (CompiledPublicStatement.kappa_eq g N repeatedPayload code).symm (List.ofFn tape) i
  rw [parameterStatement_original] at h
  exact h

/-- Both public scalar layouts preserve the literal row-major numeric address. -/
theorem parameterScalarRowLayout_val (p : Parameters) (ik : Fin p.k × Fin 256) :
    (parameterScalarRowLayout p ik).val = ik.1.val*256+ik.2.val := by
  simp [parameterScalarRowLayout, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm]

theorem parameterScalarColumnLayout_val (p : Parameters) (jl : Fin p.width × Fin 256) :
    (parameterScalarColumnLayout p jl).val = jl.1.val*256+jl.2.val := by
  simp [parameterScalarColumnLayout, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm]

theorem scalarRowLayout_numeric_val {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (ik : Fin (p.compilerParameters N).k × Fin 256) :
    (KEWitnessEncoding.scalarRowLayout p N
      (((p.generatedRowLayout N).symm ik.1), ik.2)).val = ik.1.val*256+ik.2.val :=
  (congrArg Fin.val (scalarRowLayout_numeric p N ik)).trans
    (parameterScalarRowLayout_val (p.compilerParameters N) ik)

theorem scalarColumnLayout_numeric_val {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (jl : Fin (p.compilerParameters N).width × Fin 256) :
    (KEWitnessEncoding.scalarColumnLayout p N
      (((p.generatedColumnLayout N).symm jl.1), jl.2)).val = jl.1.val*256+jl.2.val :=
  (congrArg Fin.val (scalarColumnLayout_numeric p N jl)).trans
    (parameterScalarColumnLayout_val (p.compilerParameters N) jl)

theorem commonRowCast_val {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (i : Fin ((commonProgram g).compilerParameters N).k) :
    (commonRowCast g N code i).val = i.val :=
  Fin.val_cast (congrArg Parameters.k (commonParameters_eq g N code)) i

theorem commonColumnCast_val {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (i : Fin ((commonProgram g).compilerParameters N).width) :
    (commonColumnCast g N code i).val = i.val :=
  Fin.val_cast (congrArg Parameters.width (commonParameters_eq g N code)) i

theorem commonStatementRow_val {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (ik : Fin ((commonProgram g).compilerParameters N).k × Fin 256) :
    (commonStatementRow g N code ik).val = ik.1.val*256+ik.2.val := by
  exact (scalarRowLayout_numeric_val (g.pinned code) N
    (commonRowCast g N code ik.1, ik.2)).trans
      (congrArg (fun x => x*256+ik.2.val) (commonRowCast_val g N code ik.1))

theorem commonStatementColumn_val {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (jl : Fin ((commonProgram g).compilerParameters N).width × Fin 256) :
    (commonStatementColumn g N code jl).val = jl.1.val*256+jl.2.val := by
  exact (scalarColumnLayout_numeric_val (g.pinned code) N
    (commonColumnCast g N code jl.1, jl.2)).trans
      (congrArg (fun x => x*256+jl.2.val) (commonColumnCast_val g N code jl.1))

theorem residue_natCast_val {q : Nat} [NeZero q] (x : ZMod q) :
    KEStatementEncoding.residue q (x.val : Int) = x.val := by
  simp only [KEStatementEncoding.residue, ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_eq_of_lt (ZMod.val_lt x)]

theorem commonTypedStatement_matrix_residue {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (CompiledPublicStatement.fixedLayout g N).rows)
    (j : Fin (CompiledPublicStatement.fixedLayout g N).coefficients) :
    KEStatementEncoding.residue (CompiledPublicStatement.fixedLayout g N).q
      ((commonTypedStatement g N code tape).matrix i j) =
        ((commonTypedStatement g N code tape).matrix i j).toNat := by
  let : NeZero ((commonProgram g).compilerParameters N).q :=
    ⟨by have h := ((commonProgram g).generatedModulusFact N).out; omega⟩
  exact residue_natCast_val (q := ((commonProgram g).compilerParameters N).q) _

theorem commonTypedStatement_target_residue {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (CompiledPublicStatement.fixedLayout g N).rows) :
    KEStatementEncoding.residue (CompiledPublicStatement.fixedLayout g N).q
      ((commonTypedStatement g N code tape).target i) =
        ((commonTypedStatement g N code tape).target i).toNat := by
  let : NeZero ((commonProgram g).compilerParameters N).q :=
    ⟨by have h := ((commonProgram g).generatedModulusFact N).out; omega⟩
  exact residue_natCast_val (q := ((commonProgram g).compilerParameters N).q) _

/-- Direct source-word access in the fixed original scalar row/column layout. -/
theorem commonTypedStatement_matrix_word {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (CompiledPublicStatement.fixedLayout g N).rows)
    (j : Fin (CompiledPublicStatement.fixedLayout g N).coefficients) :
    NandArithmetic.wordValue (fun b => (commonCompiledCircuit g N).eval (Fin.append code tape)
      (finProdFinEquiv (field (commonShape g N)
        ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i).1
        ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i).2
        (finProdFinEquiv ((parameterScalarColumnLayout ((commonProgram g).compilerParameters N)).symm j)).castSucc,b))) =
      ((commonTypedStatement g N code tape).matrix i j).toNat := by
  rw [commonCompiledCircuit_value]
  have h := commonScalarValue_matrix g N code tape
    ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i)
    ((parameterScalarColumnLayout ((commonProgram g).compilerParameters N)).symm j)
  exact congrArg Int.toNat h

theorem commonTypedStatement_target_word {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (CompiledPublicStatement.fixedLayout g N).rows) :
    NandArithmetic.wordValue (fun b => (commonCompiledCircuit g N).eval (Fin.append code tape)
      (finProdFinEquiv (field (commonShape g N)
        ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i).1
        ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i).2
        (Fin.last (commonShape g N).scalarColumns),b))) =
      ((commonTypedStatement g N code tape).target i).toNat := by
  rw [commonCompiledCircuit_value]
  have h := commonScalarValue_target g N code tape
    ((parameterScalarRowLayout ((commonProgram g).compilerParameters N)).symm i)
  exact congrArg Int.toNat h

end NuSeal.CompilerCompCircuit
