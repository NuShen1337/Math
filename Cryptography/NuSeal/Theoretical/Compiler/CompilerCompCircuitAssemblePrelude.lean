import Theoretical.Compiler.CompilerCompTM2Common
import Theoretical.Compiler.CompilerCompCircuitColumns
import Theoretical.Compiler.CompilerCompCircuitExpansion

set_option backward.isDefEq.respectTransparency false

/-! # Canonical residues and fixed numeric addresses for final Comp assembly -/
noncomputable section
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler CompilerMixing RingEncoding

/-- All final-stage dimensions are public and descriptor independent. -/
structure Shape where
  base : Nat
  rows : Nat
  columns : Nat
  w : Nat
  tagWidth : Nat
  q : Nat

def Shape.payload (p : Shape) : Nat := (p.columns+1)*256
def Shape.cells (p : Shape) : Nat := p.rows*p.payload
def Shape.stateBits (p : Shape) : Nat := p.cells*(p.w+1)
def Shape.inputs (p : Shape) : Nat := p.base+p.stateBits

def cell (p : Shape) (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) : Fin p.cells :=
  finProdFinEquiv (i, finProdFinEquiv (j,k))

def slot (p : Shape) (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256)
    (b : Fin (p.w+1)) : Fin p.inputs :=
  (finProdFinEquiv (cell p i j k,b)).natAdd p.base

def raw (p : Shape) (i : Fin p.base) : Fin p.inputs := i.castAdd p.stateBits

/-- All entries are wire addresses, never semantic callbacks or certificates. -/
structure Plan (p : Shape) where
  seed : Fin p.base
  zero : Fin p.base
  one : Fin p.base
  tags : Fin p.columns → Fin p.tagWidth → Fin p.base
  signs : Fin p.columns → Fin p.base

abbrev State (p : Shape) := Fin p.cells → Fin (p.w+1) → Bool

def input (p : Shape) (x : Fin p.base → Bool) (a : State p) : Fin p.inputs → Bool := frame x a

@[simp] theorem input_raw (p : Shape) (x : Fin p.base → Bool) (a : State p) (i : Fin p.base) :
    input p x a (raw p i) = x i := by exact frame_raw x a i

@[simp] theorem input_slot (p : Shape) (x : Fin p.base → Bool) (a : State p)
    (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) (b : Fin (p.w+1)) :
    input p x a (slot p i j k b) = a (cell p i j k) b := by
  exact frame_cell x a (cell p i j k) b

/-- Constant generation and modular updates keep every constructed word canonical. -/
theorem initialBits_lt {m k r : Nat} (w q : Nat) (cells : Fin k → InitialCell m r)
    (x : Fin m → Bool) (hq : 0 < q) (hfit : q ≤ 2^w) (j : Fin k) :
    wordValue (initialBits w q cells x j) < q := by
  let : NeZero q := ⟨by omega⟩
  rw [initialBits, ← KEStatementEncoding.decodeNat_eq_wordValue,
    KEStatementEncoding.decodeNat_encodeNat,
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le (hfit.trans (by simp [pow_succ])))]
  exact ZMod.val_lt _

theorem batchState_lt {m k w : Nat} (q : Nat) (u : Batch m k w) (x : Fin m → Bool)
    (a : Fin k → Fin (w+1) → Bool) (hq : 0 < q) (hfit : q ≤ 2^w)
    (ha : ∀ j, wordValue (a j) < q) (j : Fin k) : wordValue (batchState q u x a j) < q := by
  unfold batchState
  cases u j with
  | none => exact ha j
  | some sb =>
    rw [← KEStatementEncoding.decodeNat_eq_wordValue, KEStatementEncoding.decodeNat_encodeNat,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ hq).trans_le (hfit.trans (by simp [pow_succ])))]
    exact Nat.mod_lt _ hq

theorem batchesState_lt {m k w : Nat} (q : Nat) (us : List (Batch m k w)) (x : Fin m → Bool)
    (a : Fin k → Fin (w+1) → Bool) (hq : 0 < q) (hfit : q ≤ 2^w)
    (ha : ∀ j, wordValue (a j) < q) (j : Fin k) : wordValue (batchesState q x us a j) < q := by
  induction us generalizing a with
  | nil => exact ha j
  | cons u us ih => exact ih _ (batchState_lt q u x a hq hfit ha)

theorem constructionCircuit_lt {m k r : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) r) (us : List (Batch (m+2) k w))
    (x : Fin m → Bool) (hq : 0 < q) (hfit : q ≤ 2^w) (j : Fin k) :
    wordValue (fun b => (constructionCircuit seed w q cells us).eval x (finProdFinEquiv (j,b))) < q := by
  rw [constructionCircuit_eval _ _ _ _ _ _ hq hfit]
  simp only [constructionBits, Equiv.symm_apply_apply]
  exact batchesState_lt q us _ _ hq hfit (initialBits_lt w q cells _ hq hfit) j

theorem signedResidue_lt {m : Nat} (one : Fin m) (w q : Nat) (sign : Fin m)
    (a : Circuit m (w+1)) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) (ha : wordValue (a.eval x) < q) :
    wordValue ((signedResidue one w q sign a).eval x) < q := by
  simp only [signedResidue, Circuit.eval_muxWords, Circuit.eval_select, Function.comp_def]
  split_ifs
  · rw [negateResidue, Circuit.modWord_value _ _ _ _ _ ho hq hfit]
    exact Nat.mod_lt _ hq
  · exact ha

theorem signedForwardWord_lt {m n t : Nat} (seed one : Fin m) (w q : Nat)
    (tags : Fin n → Fin t → Fin m) (signs : Fin n → Fin m) (position : Fin n)
    (payload : Fin n → Fin (w+1) → Fin m) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w)
    (ha : ∀ j, wordValue (x ∘ payload j) < q) :
    wordValue ((signedForwardWord seed one w q tags signs position payload).eval x) < q := by
  apply signedResidue_lt _ _ _ _ _ _ ho hq hfit
  rw [forwardWord_eval _ _ _ _ _ _ ho]
  exact ha _

end NuSeal.CompilerCompAssembly
