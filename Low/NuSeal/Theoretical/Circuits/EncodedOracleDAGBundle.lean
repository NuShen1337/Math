import Theoretical.Circuits.EncodedOracleDAGWiring
import Theoretical.Transfer.FiniteSequentialLaw

/-!
# Reconstructed fixed unrolling of actual query circuits

Each finite-coordinate circuit occurs once in the physical syntax. Independence
is proved only after fixing the shared input, which may contain the complete
public key and H's one classical description.
-/
namespace NuSeal.EncodedOracleDAG.Circuit
open KernelExecutionCore FiniteRealLaw
open scoped BigOperators
variable {σ : Signature} {inputs count width : Nat}

def flattenBundle {count width : Nat} (ys : Fin count → Bits width) : Bits (count*width) :=
  fun i => ys (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem flattenBundle_apply (ys : Fin count → Bits width) (i : Fin count) (j : Fin width) :
    flattenBundle ys (finProdFinEquiv (i,j)) = ys i j := by simp [flattenBundle]

def bundleJoinIndex {count width : Nat} : Fin ((count+1)*width) → Fin (width+count*width) :=
  fun i =>
    let p : Fin (count+1) × Fin width := finProdFinEquiv.symm i
    Fin.cases (p.2.castAdd (count*width))
      (fun row => (finProdFinEquiv (row,p.2)).natAdd width) p.1

theorem append_flattenBundle (head : Bits width) (tail : Fin count → Bits width) :
    Fin.append head (flattenBundle tail) ∘ bundleJoinIndex = flattenBundle (Fin.cons head tail) := by
  funext i
  obtain ⟨⟨row,bit⟩,rfl⟩ := finProdFinEquiv.surjective i
  induction row using Fin.cases with
  | zero => simp [bundleJoinIndex]
  | succ row => simp [bundleJoinIndex]

def bundleCount {σ : Signature} {inputs width : Nat} :
    {count : Nat} → (Fin count → Circuit σ inputs width) → Circuit σ inputs (count*width)
  | 0,_ => select (fun i => Fin.elim0 (Fin.cast (Nat.zero_mul width) i))
  | count+1,cs =>
    ((cs 0).fanout (bundleCount (fun i : Fin count => cs i.succ))).mapOutput bundleJoinIndex

/-- Complete output law of the actual head-to-tail unrolling. -/
theorem eval_bundleCount_ordered (sem : Semantics σ)
    (cs : Fin count → Circuit σ inputs width) (x : Bits inputs) :
    (bundleCount cs).eval sem x = (ordered (fun i => (cs i).eval sem x)).map flattenBundle := by
  induction count with
  | zero =>
    apply eq_of_expect_eq
    intro test
    simp only [bundleCount,eval_select,ordered,expect_map,expect_pure]
    congr 1
    funext i
    exact Fin.elim0 (Fin.cast (Nat.zero_mul width) i)
  | succ count ih =>
    apply eq_of_expect_eq
    intro test
    simp only [bundleCount,eval_mapOutput,eval_fanout,ih,ordered,expect_map,expect_bind]
    apply expect_congr
    intro head
    apply expect_congr
    intro tail
    exact congrArg test (append_flattenBundle head tail)

/-- All failure outcomes and arbitrary real weights are retained. -/
theorem eval_bundleCount (sem : Semantics σ)
    (cs : Fin count → Circuit σ inputs width) (x : Bits inputs) :
    (bundleCount cs).eval sem x = (independent (fun i => (cs i).eval sem x)).map flattenBundle := by
  rw [eval_bundleCount_ordered,ordered_eq_independent]

@[simp] theorem constants_bundleCount (cs : Fin count → Circuit σ inputs width) :
    (bundleCount cs).program.constants = ∑ i, (cs i).program.constants := by
  induction count with
  | zero => simp [bundleCount,select,Program.constants]
  | succ count ih => simp only [bundleCount,mapOutput,constants_fanout,ih,Fin.sum_univ_succ]

@[simp] theorem gates_bundleCount (cs : Fin count → Circuit σ inputs width) :
    (bundleCount cs).program.gates = ∑ i, (cs i).program.gates := by
  induction count with
  | zero => simp [bundleCount,select,Program.gates]
  | succ count ih => simp only [bundleCount,mapOutput,gates_fanout,ih,Fin.sum_univ_succ]

@[simp] theorem calls_bundleCount (cs : Fin count → Circuit σ inputs width) :
    (bundleCount cs).program.calls = ∑ i, (cs i).program.calls := by
  induction count with
  | zero => simp [bundleCount,select,Program.calls]
  | succ count ih => simp only [bundleCount,mapOutput,calls_fanout,ih,Fin.sum_univ_succ]

@[simp] theorem oracleCost_bundleCount (cs : Fin count → Circuit σ inputs width)
    (price : σ.Op → Nat) :
    (bundleCount cs).program.oracleCost price = ∑ i, (cs i).program.oracleCost price := by
  induction count with
  | zero => simp [bundleCount,select,Program.oracleCost]
  | succ count ih => simp only [bundleCount,mapOutput,oracleCost_fanout,ih,Fin.sum_univ_succ]

/-- The derived budget applies to every actual execution path, even off support. -/
theorem execute_bundleCount_cost_le (sem : Semantics σ)
    (cs : Fin count → Circuit σ inputs width) (price : σ.Op → Nat) (x : Bits inputs)
    (path : ((bundleCount cs).execute sem x).Space) :
    traceCost (fun e : Event σ => price e.1) (((bundleCount cs).execute sem x).events path) ≤
      ∑ i, (cs i).program.oracleCost price := by
  simpa only [oracleCost_bundleCount, execute, Execution.map] using
    (bundleCount cs).program.execute_traceCost_le sem price x path

end NuSeal.EncodedOracleDAG.Circuit
