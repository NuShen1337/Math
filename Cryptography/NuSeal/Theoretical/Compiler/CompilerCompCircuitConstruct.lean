import Theoretical.Compiler.CompilerCompCircuitInitial
import Theoretical.Compiler.CompilerCompCircuitSemantics
import Theoretical.Circuits.KESelectorCircuit

set_option backward.isDefEq.respectTransparency false

/-!
# Construct initial coefficients and mix rows on ordinary descriptor/tape bits

The circuit synthesizes constants, builds every initial coefficient from its
fixed integer / descriptor-pin / raw-word syntax, and then runs the shared row
schedule. It never receives an already encoded matrix. This is the initial and
row-mixing portion of Comp; signed sorted columns and scalar expansion are
separate remaining stages.
-/
namespace NuSeal.CompilerCompCircuit
open NandArithmetic
open scoped BigOperators

/-- Canonical word for a symbolic initial coefficient evaluated on actual input. -/
noncomputable def initialBits {m k rawWidth : Nat} (w q : Nat)
    (cells : Fin k → InitialCell m rawWidth) (x : Fin m → Bool) : Fin k → Fin (w+1) → Bool :=
  fun j => KEStatementEncoding.encodeNat (w+1) ((cells j).value q x).val

theorem integerWord_value {m : Nat} (one : Fin m) (w q : Nat) (v : Int)
    (x : Fin m → Bool) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    wordValue ((integerWord one w q v).eval x) = (v : ZMod q).val := by
  let : NeZero q := ⟨by omega⟩
  exact Circuit.constWord_value _ _ _ _ ho
    ((ZMod.val_lt _).trans_le (hfit.trans (by simp [pow_succ])))

theorem initialWord_value {m rawWidth : Nat} (one : Fin m) (w q : Nat)
    (c : InitialCell m rawWidth) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    wordValue ((initialWord one w q c).eval x) = (c.value q x).val := by
  cases c with
  | integer v =>
    cases v with
    | fixed z => exact integerWord_value one w q z x ho hq hfit
    | choose bit yes no =>
      simp only [initialWord, controlledWord, Circuit.eval_muxWords, Circuit.eval_select,
        Function.comp_def, InitialCell.value, ControlledInt.eval]
      split_ifs <;> exact integerWord_value one w q _ x ho hq hfit
  | raw bits =>
    simp only [initialWord, Circuit.modWord_value _ _ _ _ _ ho hq hfit,
      Circuit.eval_select, InitialCell.value, ZMod.val_natCast]

theorem initialWord_eval {m rawWidth : Nat} (one : Fin m) (w q : Nat)
    (c : InitialCell m rawWidth) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (initialWord one w q c).eval x = KEStatementEncoding.encodeNat (w+1) (c.value q x).val := by
  rw [← KEStatementEncoding.encodeNat_decodeNat ((initialWord one w q c).eval x),
    KEStatementEncoding.decodeNat_eq_wordValue, initialWord_value one w q c x ho hq hfit]

/-- Initial words, packed in coefficient-major order. -/
noncomputable def initialCircuit {m k rawWidth : Nat} (one : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell m rawWidth) : Circuit m (k*(w+1)) :=
  Circuit.bundle (fun p => (initialWord one w q (cells (finProdFinEquiv.symm p).1)).mapOutput
    (fun _ : Fin 1 => (finProdFinEquiv.symm p).2))

theorem initialCircuit_eval {m k rawWidth : Nat} (one : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell m rawWidth) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (initialCircuit one w q cells).eval x =
      fun p => initialBits w q cells x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  funext p
  simp only [initialCircuit, Circuit.eval_bundle, Circuit.eval_mapOutput, Function.comp_def,
    initialWord_eval one w q _ x ho hq hfit, initialBits]

theorem initialCircuit_gates_le {m k rawWidth : Nat} (one : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell m rawWidth) :
    (initialCircuit one w q cells).gates ≤ k*(w+1)*initialGateBound w rawWidth := by
  simp only [initialCircuit, Circuit.gates_bundle, Circuit.gates_mapOutput]
  calc
    _ ≤ ∑ _p : Fin (k*(w+1)), initialGateBound w rawWidth :=
      Finset.sum_le_sum (fun p _ => initialWord_gates_le one w q _)
    _ = _ := by simp

/-- Construct cells and perform row batches, generating constants from an
unrestricted existing input bit. The output omits the preserved raw prefix. -/
noncomputable def constructionCircuit {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w)) :
    Circuit m (k*(w+1)) :=
  (((Circuit.select id).fanout (KESelectorCircuit.constants seed)).comp
    (((Circuit.select id).fanout (initialCircuit (KESelectorCircuit.one m) w q cells)).comp
      (batchesCircuit (KESelectorCircuit.zero m) (KESelectorCircuit.one m) q us))).mapOutput
        (fun p => p.natAdd (m+2))

/-- Transparent value semantics: initialize from code/raw words, then arithmetic updates. -/
noncomputable def constructionBits {m k rawWidth : Nat} (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w))
    (x : Fin m → Bool) : Fin (k*(w+1)) → Bool :=
  fun p => batchesState q (KESelectorCircuit.pinned x) us
    (initialBits w q cells (KESelectorCircuit.pinned x))
      (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Every ordinary input works; there are no externally pinned-input hypotheses. -/
theorem constructionCircuit_eval {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w))
    (x : Fin m → Bool) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (constructionCircuit seed w q cells us).eval x = constructionBits w q cells us x := by
  simp only [constructionCircuit, Circuit.eval_mapOutput, Circuit.eval_comp,
    Circuit.eval_fanout, Circuit.eval_select, KESelectorCircuit.constants_eval, Function.comp_id]
  change ((batchesCircuit (KESelectorCircuit.zero m) (KESelectorCircuit.one m) q us).eval
    (Fin.append (KESelectorCircuit.pinned x)
      ((initialCircuit (KESelectorCircuit.one m) w q cells).eval (KESelectorCircuit.pinned x)))) ∘
      (fun p : Fin (k*(w+1)) => p.natAdd (m+2)) = _
  rw [initialCircuit_eval _ _ _ _ _ (KESelectorCircuit.pinned_one x) hq hfit]
  change ((batchesCircuit (KESelectorCircuit.zero m) (KESelectorCircuit.one m) q us).eval
    (frame (KESelectorCircuit.pinned x) (initialBits w q cells (KESelectorCircuit.pinned x)))) ∘ _ = _
  rw [batchesCircuit_eval _ _ _ _ _ _ (KESelectorCircuit.pinned_zero x)
    (KESelectorCircuit.pinned_one x) hq hfit]
  funext p
  simp only [Function.comp_def, frame, Fin.append_right, constructionBits]

/-- Initial words decode to their actual descriptor/raw-word coefficient values. -/
theorem initialBits_cast {m k rawWidth : Nat} (w q : Nat)
    (cells : Fin k → InitialCell m rawWidth) (x : Fin m → Bool)
    (hq : 0 < q) (hfit : q ≤ 2^w) (j : Fin k) :
    (wordValue (initialBits w q cells x j) : ZMod q) = (cells j).value q x := by
  let : NeZero q := ⟨by omega⟩
  rw [initialBits, ← KEStatementEncoding.decodeNat_eq_wordValue,
    KEStatementEncoding.decodeNat_encodeNat,
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le (hfit.trans (by simp [pow_succ])))]
  exact ZMod.natCast_zmod_val _

/-- The actual constructed bits decode to chronological row mixing of the
actual initial input-driven entries. No encoded initial matrix is an input. -/
theorem constructionCircuit_rows {m rows payload rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin (rows*payload) → InitialCell (m+2) rawWidth)
    (us : List (RowOp (m+2) rows w)) (x : Fin m → Bool)
    (hq : 0 < q) (hfit : q ≤ 2^w) :
    (fun i j => (wordValue (fun b =>
      (constructionCircuit seed w q cells (rowBatches payload us)).eval x
        (finProdFinEquiv (finProdFinEquiv (i,j), b))) : ZMod q)) =
      CompilerMixing.applyRowShears (us.map (fun u => u.step (ZMod q) (KESelectorCircuit.pinned x)))
        (fun i j => (cells (finProdFinEquiv (i,j))).value q (KESelectorCircuit.pinned x)) := by
  rw [constructionCircuit_eval seed w q cells _ x hq hfit]
  have hinit : decodeCells q (initialBits w q cells (KESelectorCircuit.pinned x)) =
      fun i j => (cells (finProdFinEquiv (i,j))).value q (KESelectorCircuit.pinned x) := by
    funext i j
    exact initialBits_cast w q cells _ hq hfit _
  have h := rowBatches_decode payload us q hq hfit (KESelectorCircuit.pinned x)
    (initialBits w q cells (KESelectorCircuit.pinned x))
  rw [hinit] at h
  unfold decodeCells at h
  simpa only [constructionBits, Equiv.symm_apply_apply] using h

def constructionGateBound (k w rawWidth stages : Nat) : Nat :=
  3 + k*(w+1)*initialGateBound w rawWidth + stages*(k*(w+1)*affineGateBound w)

theorem constructionCircuit_gates_le {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w)) :
    (constructionCircuit seed w q cells us).gates ≤ constructionGateBound k w rawWidth us.length := by
  simp only [constructionCircuit, Circuit.gates_mapOutput, Circuit.gates_comp,
    Circuit.gates_fanout, Circuit.gates_select, KESelectorCircuit.constants_gates, Nat.zero_add]
  have hi := initialCircuit_gates_le (KESelectorCircuit.one m) w q cells
  have hu := batchesCircuit_gates_le (KESelectorCircuit.zero m) (KESelectorCircuit.one m) q us
  unfold constructionGateBound
  omega

end NuSeal.CompilerCompCircuit
