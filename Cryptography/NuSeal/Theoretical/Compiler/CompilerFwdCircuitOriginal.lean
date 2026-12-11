import Theoretical.Compiler.CompilerFwdCircuitSigned
import Theoretical.Compiler.CompiledPublicData

/-! # Exact connection to RawScalarFwd and the original guarded witness -/
noncomputable section
namespace NuSeal.CompilerFwdCircuit
open Compiler CompilerCompCircuit CompilerMatrix CompilerMixing NandArithmetic SourceEncoding

/-- Unchanged scalar order: original module column, then polynomial degree. -/
def scalarLayout (p : Parameters) : (Fin p.width × Fin 256) ≃ Fin p.coefficientCount :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

theorem scalarLayout_original {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (jk : Fin (p.compilerParameters N).width × Fin 256) :
    KEWitnessEncoding.scalarColumnLayout p N (((p.generatedColumnLayout N).symm jk.1), jk.2) =
      scalarLayout (p.compilerParameters N) jk := by
  simp only [KEWitnessEncoding.scalarColumnLayout, scalarLayout, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.apply_symm_apply, Prod.mk.eta]

theorem parameterSignedForward_original {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (x : Fin n → Bool) (j : Fin (p.compilerParameters N).width) (k : Fin 256) :
    parameterSignedForward (p.compilerParameters N) p.clauseTable bits (p.program.eval x) j k =
      p.RawScalarFwd N bits x (((p.generatedColumnLayout N).symm j), k) := by
  simp only [parameterSignedForward, parameterForward, PinnedProgram.RawScalarFwd,
    CompilerExpansion.integerVector, PinnedProgram.RawFwd, PinnedProgram.GeneratedFwd,
    PinnedProgram.MatrixFwd, PinnedProgram.Fwd, signedPermute,
    PinnedProgram.rawPermutation, PinnedProgram.rawSigns, Equiv.trans_apply, Equiv.apply_symm_apply]
  unfold parameterSigns parameterPermutation PinnedProgram.wordWidth PinnedProgram.tagWidth signAction
  split_ifs <;> rfl

def parameterWitness (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v))
    (bits : List Bool) (assignment : Fin p.v → Bool) :
    KEWitnessEncoding.Witness p.coefficientCount p.radius :=
  KEWitnessEncoding.encode p.radius (fun i =>
    parameterSignedForward p clauses bits assignment ((scalarLayout p).symm i).1 ((scalarLayout p).symm i).2)

/-- This auxiliary presentation is literally the existing Fwd codec. -/
theorem parameterWitness_original {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (x : Fin n → Bool) :
    parameterWitness (p.compilerParameters N) p.clauseTable bits (p.program.eval x) =
      KEWitnessEncoding.encode (p.compilerParameters N).radius
        (KEWitnessEncoding.flattenAnswer p N (p.RawScalarFwd N bits x)) := by
  apply congrArg (KEWitnessEncoding.encode (p.compilerParameters N).radius)
  funext i
  obtain ⟨jk,rfl⟩ := (scalarLayout (p.compilerParameters N)).surjective i
  simp only [Equiv.symm_apply_apply]
  rw [← scalarLayout_original p N jk]
  simp only [KEWitnessEncoding.flattenAnswer, Equiv.symm_apply_apply]
  exact parameterSignedForward_original p N bits x jk.1 jk.2

/-- Parameter transports change no physical bit, clause, or assignment. -/
theorem parameterWitness_congr {p p' : Parameters} (h : p = p')
    (cs : Fin p.c → Clause (Fin p.v)) (cs' : Fin p'.c → Clause (Fin p'.v))
    (hc : HEq cs cs') (x : Fin p.v → Bool) (x' : Fin p'.v → Bool) (hx : HEq x x')
    (bits : List Bool) (i : Fin (KEWitnessEncoding.witnessLength p.coefficientCount p.radius)) :
    parameterWitness p cs bits x i = parameterWitness p' cs' bits x'
      (Fin.cast (congrArg (fun p : Parameters => KEWitnessEncoding.witnessLength p.coefficientCount p.radius) h) i) := by
  cases h; cases hc; cases hx; rfl

/-- Common typed output, fixed by g,N and receiving all three ordinary data inputs. -/
def commonWitness {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) : CompiledPublicData.Witness g N :=
  parameterWitness (params g N) (commonClauseTable g code) (List.ofFn tape)
    (g.program.eval (evaluatorInputs code point))

/-- Exact original guarded CompiledPublicData.witness on all points. No
acceptance premise changes the functional behavior at an invalid point. -/
theorem commonWitness_original {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N) (point : Fin a → Bool) :
    commonWitness g N code tape point = CompiledPublicData.witness g N point code tape := by
  funext i
  have h := parameterWitness_congr (commonParameters_eq g N code)
    (commonClauseTable g code) (g.pinned code).clauseTable
    (precompose_fin_cast_heq (commonClauseLength g code) _)
    (g.program.eval (evaluatorInputs code point)) (g.program.eval (evaluatorInputs code point))
    (HEq.rfl) (List.ofFn tape) i
  have ho := congrFun (parameterWitness_original (g.pinned code) N (List.ofFn tape)
    (evaluatorInputs code point))
    (Fin.cast (congrArg (fun p : Parameters => KEWitnessEncoding.witnessLength p.coefficientCount p.radius)
      (commonParameters_eq g N code)) i)
  exact h.trans ho

end NuSeal.CompilerFwdCircuit
