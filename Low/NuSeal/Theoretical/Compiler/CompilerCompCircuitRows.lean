import Theoretical.Compiler.CompilerCompCircuitArithmetic
import Theoretical.Primitives.KEStatementEncodingArithmetic

/-!
# Sequential shared-state NAND row updates

The input prefix contains raw public tape bits and the state suffix contains
coefficient words. Each update appends one finite DAG and passes its state to
the next update. Earlier stages are never expanded again. A compiler row shear
is obtained by listing one update for each column/degree coefficient, using the
same scalar word and distinct source and target rows.
-/
namespace NuSeal.CompilerCompCircuit
open NandArithmetic
open scoped BigOperators

/-- A fixed update address and a scalar word selected from the original input. -/
structure Update (m k w : Nat) where
  target : Fin k
  source : Fin k
  scalar : Fin (w+1) → Fin m

/-- Ordinary input followed by the current, coefficient-major word array. -/
def frame {m k w : Nat} (x : Fin m → Bool) (a : Fin k → Fin (w+1) → Bool) :
    Fin (m+k*(w+1)) → Bool :=
  Fin.append x (fun p => a (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)

def cellWire (m : Nat) {k w : Nat} (j : Fin k) (b : Fin (w+1)) :
    Fin (m+k*(w+1)) := (finProdFinEquiv (j,b)).natAdd m

def cellWord (m : Nat) {k w : Nat} (j : Fin k) :
    Circuit (m+k*(w+1)) (w+1) := Circuit.select (cellWire m j)

@[simp] theorem frame_raw {m k w : Nat} (x : Fin m → Bool)
    (a : Fin k → Fin (w+1) → Bool) (j : Fin m) :
    frame x a (j.castAdd (k*(w+1))) = x j := by simp [frame]

@[simp] theorem frame_cell {m k w : Nat} (x : Fin m → Bool)
    (a : Fin k → Fin (w+1) → Bool) (j : Fin k) (b : Fin (w+1)) :
    frame x a (cellWire m j b) = a j b := by simp only [frame, cellWire, Fin.append_right, Equiv.symm_apply_apply]

@[simp] theorem cellWord_eval {m k w : Nat} (x : Fin m → Bool)
    (a : Fin k → Fin (w+1) → Bool) (j : Fin k) :
    (cellWord m j).eval (frame x a) = a j := by funext b; simp [cellWord]

/-- Arithmetic circuit for one addressed target, with raw scalar bits as data. -/
def updateWord {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Update m k w) :
    Circuit (m+k*(w+1)) (w+1) :=
  affineMod (zero.castAdd _) (one.castAdd _) w q (cellWord m u.target)
    (Circuit.select (fun b => (u.scalar b).castAdd _)) (cellWord m u.source)

/-- Only the target word is replaced. All original input wires survive. -/
def updateCircuit {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Update m k w) :
    Circuit (m+k*(w+1)) (m+k*(w+1)) :=
  (Circuit.select (fun i : Fin m => i.castAdd _)).fanout
    (Circuit.bundle (fun p : Fin (k*(w+1)) =>
      let jb := finProdFinEquiv.symm p
      if jb.1 = u.target then
        (updateWord zero one q u).mapOutput (fun _ : Fin 1 => jb.2)
      else Circuit.select (fun _ : Fin 1 => cellWire m jb.1 jb.2)))

/-- A transparent arithmetic state update, independent of circuit evaluation. -/
def updateState {m k w : Nat} (q : Nat) (u : Update m k w) (x : Fin m → Bool)
    (a : Fin k → Fin (w+1) → Bool) : Fin k → Fin (w+1) → Bool :=
  fun j => if j = u.target then
    KEStatementEncoding.encodeNat (w+1)
      ((wordValue (a u.target) + wordValue (x ∘ u.scalar) * wordValue (a u.source)) % q)
    else a j

theorem updateWord_eval {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Update m k w)
    (x : Fin m → Bool) (a : Fin k → Fin (w+1) → Bool)
    (hz : x zero = false) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (updateWord zero one q u).eval (frame x a) =
      KEStatementEncoding.encodeNat (w+1)
        ((wordValue (a u.target) + wordValue (x ∘ u.scalar) * wordValue (a u.source)) % q) := by
  rw [← KEStatementEncoding.encodeNat_decodeNat ((updateWord zero one q u).eval (frame x a)),
    KEStatementEncoding.decodeNat_eq_wordValue]
  apply congrArg (KEStatementEncoding.encodeNat (w+1))
  unfold updateWord
  rw [affineMod_value _ _ _ _ _ _ _ _ (by simpa using hz) (by simpa using ho) hq hfit]
  simp only [cellWord_eval, Circuit.eval_select]
  simp only [Function.comp_def, frame_raw]

theorem updateCircuit_eval {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Update m k w)
    (x : Fin m → Bool) (a : Fin k → Fin (w+1) → Bool)
    (hz : x zero = false) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (updateCircuit zero one q u).eval (frame x a) = frame x (updateState q u x a) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun p => ?_) i
  · simp [updateCircuit, frame, Function.comp_def]
  · simp only [updateCircuit, Circuit.eval_fanout, Fin.append_right, Circuit.eval_bundle]
    conv_rhs => rw [frame, Fin.append_right]
    change (if (finProdFinEquiv.symm p).1 = u.target then
      (updateWord zero one q u).mapOutput (fun _ : Fin 1 => (finProdFinEquiv.symm p).2)
      else Circuit.select (fun _ : Fin 1 => cellWire m (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm p).2)).eval (frame x a) 0 =
      updateState q u x a (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    split_ifs with h
    · rw [Circuit.eval_mapOutput, updateWord_eval zero one q u x a hz ho hq hfit]
      simp only [Function.comp_def, updateState, ite_eq_left h]
    · simp only [Circuit.eval_select, Function.comp_def, frame_cell, updateState, ite_eq_right h]

/-- Chronological composition, carrying one shared state between stages. -/
def updatesCircuit {m k w : Nat} (zero one : Fin m) (q : Nat) :
    List (Update m k w) → Circuit (m+k*(w+1)) (m+k*(w+1))
  | [] => Circuit.select id
  | u :: us => (updateCircuit zero one q u).comp (updatesCircuit zero one q us)

def updatesState {m k w : Nat} (q : Nat) (x : Fin m → Bool) :
    List (Update m k w) → (Fin k → Fin (w+1) → Bool) → (Fin k → Fin (w+1) → Bool)
  | [], a => a
  | u :: us, a => updatesState q x us (updateState q u x a)

theorem updatesCircuit_eval {m k w : Nat} (zero one : Fin m) (q : Nat)
    (us : List (Update m k w)) (x : Fin m → Bool) (a : Fin k → Fin (w+1) → Bool)
    (hz : x zero = false) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (updatesCircuit zero one q us).eval (frame x a) = frame x (updatesState q x us a) := by
  induction us generalizing a with
  | nil => rfl
  | cons u us ih =>
    simp only [updatesCircuit, Circuit.eval_comp, updateCircuit_eval zero one q u x a hz ho hq hfit,
      ih, updatesState]

theorem updateWord_gates_le {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Update m k w) :
    (updateWord zero one q u).gates ≤ affineGateBound w := by
  simpa [updateWord, cellWord] using
    affineMod_gates_le (zero.castAdd (k*(w+1))) (one.castAdd (k*(w+1))) w q
      (cellWord m u.target) (Circuit.select (fun b => (u.scalar b).castAdd _)) (cellWord m u.source)

theorem updateCircuit_gates_le {m k w : Nat} (zero one : Fin m) (q : Nat) (u : Update m k w) :
    (updateCircuit zero one q u).gates ≤ k*(w+1)*affineGateBound w := by
  simp only [updateCircuit, Circuit.gates_fanout, Circuit.gates_select,
    Nat.zero_add, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _p : Fin (k*(w+1)), affineGateBound w := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs <;> simp only [Circuit.gates_mapOutput, Circuit.gates_select]
      · exact updateWord_gates_le zero one q u
      · exact Nat.zero_le _
    _ = _ := by simp

/-- Linear in the number of sequential updates: no exponential formula tree. -/
theorem updatesCircuit_gates_le {m k w : Nat} (zero one : Fin m) (q : Nat)
    (us : List (Update m k w)) :
    (updatesCircuit zero one q us).gates ≤ us.length*(k*(w+1)*affineGateBound w) := by
  induction us with
  | nil => simp [updatesCircuit]
  | cons u us ih =>
    simp only [updatesCircuit, Circuit.gates_comp, List.length_cons]
    have h := updateCircuit_gates_le zero one q u
    nlinarith

end NuSeal.CompilerCompCircuit
