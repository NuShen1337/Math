import Theoretical.Circuits.EncodedOracleDAGBundle
import Theoretical.Circuits.EncodedOracleDAGWiringTrace
import Theoretical.Recovery.CountExtractorCircuit

/-!
# One actual H circuit followed by the complete fixed-context query table

All preprocessing and postprocessing below is supplied as actual NAND syntax.
The query circuits are unrolled exactly once per requested sample. The shared
input to those queries contains the one classical result of H; its law is never
resampled within a row or between rows. This relative construction does not
assert that arbitrary real or quantum primitive kernels have a classical backend.
-/
namespace NuSeal.EncodedExtractionController
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

variable {σ : Signature} {input context desc length n : Nat}

def repeatQuery (q : Circuit σ input 1) (n : Nat) : Circuit σ input n :=
  (Circuit.bundleCount (fun _ : Fin n => q)).mapOutput
    (fun i => finProdFinEquiv (i,(0 : Fin 1)))

theorem repeatQuery_law (sem : Semantics σ) (q : Circuit σ input 1)
    (n : Nat) (x : Bits input) :
    (repeatQuery q n).eval sem x = ((q.eval sem x).map (fun y => y 0)).iid n := by
  rw [repeatQuery,Circuit.eval_mapOutput,Circuit.eval_bundleCount,law_map_map]
  change _ = independent (fun _ : Fin n => (q.eval sem x).map (fun y => y 0))
  rw [← independent_map (fun _ : Fin n => q.eval sem x) (fun _ y => y 0)]
  congr 1
  funext ys i
  simp [Circuit.flattenBundle]

def sampleTable (queries : Fin (length+2) → Circuit σ input 1) (n : Nat) :
    Circuit σ input ((length+2)*n) :=
  Circuit.bundleCount (fun row => repeatQuery (queries row) n)

/-- Independence is derived at each fixed complete context, including bad ones. -/
theorem sampleTable_law (sem : Semantics σ)
    (queries : Fin (length+2) → Circuit σ input 1) (n : Nat) (x : Bits input) :
    (sampleTable queries n).eval sem x =
      (fixedKeySamples (fun row => ((queries row).eval sem x).map (fun y => y 0)) n).map
        CountExtractorCircuit.flatten := by
  simp only [sampleTable,Circuit.eval_bundleCount,repeatQuery_law,fixedKeySamples]
  rfl

/-- The exact original count NAND graph follows the actual sampled table. -/
def countRun (queries : Fin (length+2) → Circuit σ input 1) (n : Nat) (hn : 0<n) :
    Circuit σ input length :=
  (sampleTable queries n).comp (Circuit.ofNand (CountExtractorCircuit.circuit length n hn))

theorem countRun_law (sem : Semantics σ)
    (queries : Fin (length+2) → Circuit σ input 1) (n : Nat) (hn : 0<n) (x : Bits input) :
    (countRun queries n hn).eval sem x =
      (fixedKeySamples (fun row => ((queries row).eval sem x).map (fun y => y 0)) n).map
        countExtractor := by
  apply eq_of_expect_eq
  intro test
  simp only [countRun,Circuit.eval_comp,sampleTable_law,expect_bind,expect_map,
    Circuit.eval_ofNand,expect_pure,CountExtractorCircuit.circuit_flatten_eval]

/-- H runs once, its input is retained, and actual NAND preprocessing prepares
the one shared runtime context before any fresh query sample is executed. -/
def extraction (H : Circuit σ input desc)
    (prepare : NandArithmetic.Circuit (input+desc) context)
    (queries : Fin (length+2) → Circuit σ context 1) (n : Nat) (hn : 0<n) :
    Circuit σ input length :=
  H.keepInput.comp ((Circuit.ofNand prepare).comp (countRun queries n hn))

theorem extraction_law (sem : Semantics σ) (H : Circuit σ input desc)
    (prepare : NandArithmetic.Circuit (input+desc) context)
    (queries : Fin (length+2) → Circuit σ context 1) (n : Nat) (hn : 0<n) (p : Bits input) :
    (extraction H prepare queries n hn).eval sem p =
      (H.eval sem p).bind (fun d =>
        (fixedKeySamples (fun row =>
          ((queries row).eval sem (prepare.eval (Fin.append p d))).map (fun y => y 0)) n).map
            countExtractor) := by
  apply eq_of_expect_eq
  intro test
  simp only [extraction,Circuit.eval_comp,Circuit.eval_keepInput,Circuit.eval_ofNand,
    expect_bind,expect_map,expect_pure,countRun_law]

/-- Executable public T: the final NAND graph consumes the original public input
and the actual full sample table. It can be the already proved Comp/count/verify
graph, so no semantic Good event enters this controller. -/
def publicTest (H : Circuit σ input desc)
    (prepare : NandArithmetic.Circuit (input+desc) context)
    (queries : Fin (length+2) → Circuit σ context 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (input+(length+2)*n) 1) :
    Circuit σ input 1 :=
  (H.keepInput.comp ((Circuit.ofNand prepare).comp (sampleTable queries n))).keepInput.comp
    (Circuit.ofNand verifyTable)

theorem publicTest_law (sem : Semantics σ) (H : Circuit σ input desc)
    (prepare : NandArithmetic.Circuit (input+desc) context)
    (queries : Fin (length+2) → Circuit σ context 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (input+(length+2)*n) 1) (p : Bits input) :
    (publicTest H prepare queries n verifyTable).eval sem p =
      (H.eval sem p).bind (fun d =>
        (fixedKeySamples (fun row =>
          ((queries row).eval sem (prepare.eval (Fin.append p d))).map (fun y => y 0)) n).map
            (fun table => verifyTable.eval (Fin.append p (CountExtractorCircuit.flatten table)))) := by
  apply eq_of_expect_eq
  intro test
  simp only [publicTest,Circuit.eval_comp,Circuit.eval_keepInput,Circuit.eval_ofNand,
    expect_bind,expect_map,expect_pure,sampleTable_law]

@[simp] theorem calls_repeatQuery (q : Circuit σ input 1) (n : Nat) :
    (repeatQuery q n).program.calls = n*q.program.calls := by
  simp [repeatQuery,Circuit.mapOutput]

@[simp] theorem cost_repeatQuery (price : σ.Op → Nat) (q : Circuit σ input 1) (n : Nat) :
    (repeatQuery q n).program.oracleCost price = n*q.program.oracleCost price := by
  simp [repeatQuery,Circuit.mapOutput]

@[simp] theorem calls_sampleTable (queries : Fin (length+2) → Circuit σ input 1) (n : Nat) :
    (sampleTable queries n).program.calls = ∑ row, n*(queries row).program.calls := by
  simp [sampleTable]

@[simp] theorem cost_sampleTable (price : σ.Op → Nat)
    (queries : Fin (length+2) → Circuit σ input 1) (n : Nat) :
    (sampleTable queries n).program.oracleCost price =
      ∑ row, n*(queries row).program.oracleCost price := by
  simp [sampleTable]

theorem publicTest_calls (H : Circuit σ input desc)
    (prepare : NandArithmetic.Circuit (input+desc) context)
    (queries : Fin (length+2) → Circuit σ context 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (input+(length+2)*n) 1) :
    (publicTest H prepare queries n verifyTable).program.calls =
      H.program.calls + ∑ row, n*(queries row).program.calls := by
  simp [publicTest,Circuit.keepInput,Circuit.ofNand]

theorem publicTest_cost (price : σ.Op → Nat) (H : Circuit σ input desc)
    (prepare : NandArithmetic.Circuit (input+desc) context)
    (queries : Fin (length+2) → Circuit σ context 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (input+(length+2)*n) 1) :
    (publicTest H prepare queries n verifyTable).program.oracleCost price =
      H.program.oracleCost price + ∑ row, n*(queries row).program.oracleCost price := by
  simp [publicTest,Circuit.keepInput,Circuit.ofNand]

end NuSeal.EncodedExtractionController
