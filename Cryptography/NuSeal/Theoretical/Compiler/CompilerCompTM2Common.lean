import Theoretical.Compiler.CompilerCompCircuitCommon

set_option backward.isDefEq.respectTransparency false

/-!
# A fixed evaluator-graph TM2 for original initial data and cyclic row mixing

One machine is fixed by g and N before descriptor/tape sampling. Its ordinary
input is precisely descriptor bits followed by the original public tape. The
trace theorem covers internally built G/t coefficients, not supplied matrix
encodings. Sorted signed columns and the final scalar assembly remain separate.
-/
noncomputable section
namespace NuSeal.CompilerCompCircuit
open Compiler CompilerMixing RingEncoding NandArithmetic Turing Computability FiniteRealLaw

def commonRowTimeBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  constructionTimeBound (commonInputLength g N) (commonCells g N) ((commonProgram g).wordWidth N)
    ((commonProgram g).wordWidth N) ((commonProgram g).compilerParameters N).k

def commonRowOutputsInTime {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (commonRowCircuit g N)) (List.ofFn x)
      (some (List.ofFn (commonRowBits g N x))) (commonRowTimeBound g N) := by
  have h := constructionOutputsInTime (commonSeed g N) ((commonProgram g).wordWidth N)
    ((commonProgram g).compilerParameters N).q (commonInitialCell g N)
    (rowBatches (commonPayload g N) (commonRowOps g N))
    (lt_trans Nat.zero_lt_one (((commonProgram g).generatedModulusFact N).out))
    (generated_wordWidth_fit _ _) x
  have hlen : (rowBatches (commonPayload g N) (commonRowOps g N)).length =
      ((commonProgram g).compilerParameters N).k := by
    simp only [rowBatches, commonRowOps, List.length_map, List.length_ofFn]
  simpa only [commonRowCircuit, commonRowBits, commonRowTimeBound, hlen] using h

def commonRowMachineOutput {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) :
    Fin (commonCells g N*((commonProgram g).wordWidth N+1)) → Bool :=
  constructionMachineOutput (commonSeed g N) ((commonProgram g).wordWidth N)
    ((commonProgram g).compilerParameters N).q (commonInitialCell g N)
    (rowBatches (commonPayload g N) (commonRowOps g N)) x

theorem commonRowMachineOutput_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) :
    commonRowMachineOutput g N x = commonRowBits g N x :=
  constructionMachineOutput_eq _ _ _ _ _
    (lt_trans Nat.zero_lt_one (((commonProgram g).generatedModulusFact N).out))
    (generated_wordWidth_fit _ _) x

/-- The genuine coefficient statement reads the real certified TM2 output stack. -/
theorem commonRowMachineOutput_coefficient {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (((commonProgram g).compilerParameters N).k))
    (j : Fin (((commonProgram g).compilerParameters N).width+1)) (k : Fin 256) :
    (wordValue (fun b => commonRowMachineOutput g N (Fin.append code tape)
      (finProdFinEquiv (finProdFinEquiv (i, finProdFinEquiv (j,k)), b))) :
        ZMod ((commonProgram g).compilerParameters N).q) =
      coeffEquiv (by decide)
        (applyRowShears ((commonRowOps g N).map (fun u => u.step
          (Rq ((commonProgram g).compilerParameters N).q 256)
          (KESelectorCircuit.pinned (Fin.append code tape)))) (commonUnmixed g N code tape) i j) k := by
  rw [commonRowMachineOutput_eq, ← commonRowCircuit_eval]
  exact commonRowCircuit_coefficient g N code tape i j k

/-- Exact law for the single common machine, with arbitrary joint code/tape input. -/
theorem commonRowMachineOutput_jointLaw {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (μ : FiniteRealLaw ((Fin s → Bool) × (Fin ((commonProgram g).rawTapeLength N) → Bool))) :
    μ.map (fun z => commonRowMachineOutput g N (Fin.append z.1 z.2)) =
      μ.map (fun z => commonRowBits g N (Fin.append z.1 z.2)) := by
  congr 1
  funext z
  exact commonRowMachineOutput_eq g N _

/-- Complete finite-control description, including all callback truth tables. -/
theorem commonRow_control_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header (commonInputLength g N))
      (NandTM2Framing.suffix (commonRowCircuit g N))).length ≤
        433*(constructionLiteralBound (commonInputLength g N) (commonCells g N)
          ((commonProgram g).wordWidth N) ((commonProgram g).wordWidth N)
          ((commonProgram g).compilerParameters N).k + 30)^2 := by
  have hlen : (rowBatches (commonPayload g N) (commonRowOps g N)).length =
      ((commonProgram g).compilerParameters N).k := by
    simp only [rowBatches, commonRowOps, List.length_map, List.length_ofFn]
  simpa only [commonRowCircuit, hlen] using
    constructionCircuit_control_le (commonSeed g N) ((commonProgram g).wordWidth N)
      ((commonProgram g).compilerParameters N).q (commonInitialCell g N)
      (rowBatches (commonPayload g N) (commonRowOps g N))

end NuSeal.CompilerCompCircuit
