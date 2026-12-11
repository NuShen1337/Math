import Theoretical.Compiler.CompilerCompCircuitRows

/-!
# Parallel coefficient updates with sequentially shared rows

A batch reads the old state for all of its output words. Therefore one row
shear updates all columns and degrees simultaneously, including when the last
cyclic shear reads a row modified earlier in the sequence.
-/
namespace NuSeal.CompilerCompCircuit
open NandArithmetic
open scoped BigOperators

abbrev Batch (m k w : Nat) := Fin k → Option (Fin k × (Fin (w+1) → Fin m))

def batchCircuit {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Batch m k w) :
    Circuit (m+k*(w+1)) (m+k*(w+1)) :=
  (Circuit.select (fun i : Fin m => i.castAdd _)).fanout
    (Circuit.bundle (fun p : Fin (k*(w+1)) =>
      let jb := finProdFinEquiv.symm p
      match u jb.1 with
      | some (source, scalar) =>
          (updateWord zero one q ⟨jb.1, source, scalar⟩).mapOutput (fun _ : Fin 1 => jb.2)
      | none => Circuit.select (fun _ : Fin 1 => cellWire m jb.1 jb.2)))

def batchState {m k w : Nat} (q : Nat) (u : Batch m k w) (x : Fin m → Bool)
    (a : Fin k → Fin (w+1) → Bool) : Fin k → Fin (w+1) → Bool :=
  fun j => match u j with
  | some (source, scalar) => KEStatementEncoding.encodeNat (w+1)
      ((wordValue (a j) + wordValue (x ∘ scalar) * wordValue (a source)) % q)
  | none => a j

theorem batchCircuit_eval {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Batch m k w)
    (x : Fin m → Bool) (a : Fin k → Fin (w+1) → Bool)
    (hz : x zero = false) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (batchCircuit zero one q u).eval (frame x a) = frame x (batchState q u x a) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun p => ?_) i
  · simp [batchCircuit, frame, Function.comp_def]
  · simp only [batchCircuit, Circuit.eval_fanout, Fin.append_right, Circuit.eval_bundle]
    conv_rhs => rw [frame, Fin.append_right]
    cases h : u (finProdFinEquiv.symm p).1 with
    | none => simp only [h, Circuit.eval_select, Function.comp_def, frame_cell, batchState]
    | some sb =>
      rcases sb with ⟨source, scalar⟩
      simp only [Circuit.eval_mapOutput, Function.comp_def]
      rw [updateWord_eval zero one q _ x a hz ho hq hfit]
      simp only [batchState, h]

def batchesCircuit {m k w : Nat} (zero one : Fin m) (q : Nat) :
    List (Batch m k w) → Circuit (m+k*(w+1)) (m+k*(w+1))
  | [] => Circuit.select id
  | u :: us => (batchCircuit zero one q u).comp (batchesCircuit zero one q us)

def batchesState {m k w : Nat} (q : Nat) (x : Fin m → Bool) :
    List (Batch m k w) → (Fin k → Fin (w+1) → Bool) → (Fin k → Fin (w+1) → Bool)
  | [], a => a
  | u :: us, a => batchesState q x us (batchState q u x a)

theorem batchesCircuit_eval {m k w : Nat} (zero one : Fin m) (q : Nat)
    (us : List (Batch m k w)) (x : Fin m → Bool) (a : Fin k → Fin (w+1) → Bool)
    (hz : x zero = false) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (batchesCircuit zero one q us).eval (frame x a) = frame x (batchesState q x us a) := by
  induction us generalizing a with
  | nil => rfl
  | cons u us ih =>
    simp only [batchesCircuit, Circuit.eval_comp, batchCircuit_eval zero one q u x a hz ho hq hfit,
      ih, batchesState]

theorem batchCircuit_gates_le {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Batch m k w) :
    (batchCircuit zero one q u).gates ≤ k*(w+1)*affineGateBound w := by
  simp only [batchCircuit, Circuit.gates_fanout, Circuit.gates_select,
    Nat.zero_add, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _p : Fin (k*(w+1)), affineGateBound w := by
      apply Finset.sum_le_sum
      intro p _
      cases h : u (finProdFinEquiv.symm p).1 with
      | none => simp []
      | some sb =>
        rcases sb with ⟨source, scalar⟩
        simp only [Circuit.gates_mapOutput]
        exact updateWord_gates_le zero one q _
    _ = _ := by simp

theorem batchesCircuit_gates_le {m k w : Nat} (zero one : Fin m) (q : Nat)
    (us : List (Batch m k w)) :
    (batchesCircuit zero one q us).gates ≤ us.length*(k*(w+1)*affineGateBound w) := by
  induction us with
  | nil => simp [batchesCircuit]
  | cons u us ih =>
    simp only [batchesCircuit, Circuit.gates_comp, List.length_cons]
    have h := batchCircuit_gates_le zero one q u
    nlinarith

/-- A row operation over all payload slots; payload may contain matrix entries,
all 256 coefficients, and the target column together. -/
def rowBatch {m rows w : Nat} (payload : Nat) (target source : Fin rows)
    (scalar : Fin (w+1) → Fin m) : Batch m (rows*payload) w :=
  fun j => if (finProdFinEquiv.symm j).1 = target then
    some (finProdFinEquiv (source, (finProdFinEquiv.symm j).2), scalar) else none

theorem rowBatch_apply {m rows w : Nat} (payload : Nat) (target source : Fin rows)
    (scalar : Fin (w+1) → Fin m) (i : Fin rows) (j : Fin payload) :
    rowBatch payload target source scalar (finProdFinEquiv (i,j)) =
      if i = target then some (finProdFinEquiv (source,j), scalar) else none := by
  simp only [rowBatch, Equiv.symm_apply_apply]

/-- Exact natural arithmetic semantics of one complete row shear. -/
theorem rowBatch_value {m rows w : Nat} (payload : Nat) (target source : Fin rows)
    (scalar : Fin (w+1) → Fin m) (q : Nat) (hq : 0 < q) (hfit : q ≤ 2^w)
    (x : Fin m → Bool) (a : Fin (rows*payload) → Fin (w+1) → Bool)
    (i : Fin rows) (j : Fin payload) :
    wordValue (batchState q (rowBatch payload target source scalar) x a (finProdFinEquiv (i,j))) =
      if i = target then (wordValue (a (finProdFinEquiv (i,j))) +
        wordValue (x ∘ scalar) * wordValue (a (finProdFinEquiv (source,j)))) % q
      else wordValue (a (finProdFinEquiv (i,j))) := by
  unfold batchState
  rw [rowBatch_apply]
  split_ifs with h
  · rw [← KEStatementEncoding.decodeNat_eq_wordValue, KEStatementEncoding.decodeNat_encodeNat]
    apply Nat.mod_eq_of_lt
    exact (Nat.mod_lt _ hq).trans_le (hfit.trans (by simp [pow_succ]))
  · rfl

end NuSeal.CompilerCompCircuit
