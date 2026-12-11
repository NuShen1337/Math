import Theoretical.Compiler.CompilerCompCircuitSemantics
import Theoretical.Compiler.CompilerCompCircuitInitial
import Theoretical.Compiler.CompilerTagCircuit

set_option backward.isDefEq.respectTransparency false

/-!
# Initial filler coefficients and cyclic shears at original raw-tape offsets

The shared row schedule reads the original row-scalar section. It processes
rows in original chronological order, with cyclic last-to-first dependency.
The filler input uses the exact row/column/degree word layout from RawTape.
-/
namespace NuSeal.CompilerCompCircuit
open Compiler NandArithmetic CompilerMixing RingEncoding

/-- One bit in an original row-scalar word. -/
def tapeRowSlot (a b rows columns ww tw : Nat) (i : Fin rows) (bit : Fin ww) :
    Fin (publicTapeLength a b rows columns ww tw) :=
  ⟨rowWordOffset a b ww i.val + bit.val,
    rowWordOffset_in_tape a b rows columns ww tw i.val bit.val i.isLt bit.isLt⟩

/-- One bit in an original raw filler coefficient, including its degree index. -/
def tapeFillerSlot (a b rows columns ww tw : Nat)
    (i : Fin a) (j : Fin b) (k : Fin 256) (bit : Fin ww) :
    Fin (publicTapeLength a b rows columns ww tw) :=
  ⟨fillerWordOffset b ww i.val j.val k.val + bit.val,
    fillerWordOffset_in_tape a b rows columns ww tw i.val j.val k.val bit.val
      i.isLt j.isLt k.isLt bit.isLt⟩

theorem tapeRowSlot_value (a b rows columns ww tw : Nat)
    (x : Fin (publicTapeLength a b rows columns ww tw) → Bool) (i : Fin rows) :
    wordValue (x ∘ tapeRowSlot a b rows columns ww tw i) =
      readWord (List.ofFn x) (rowWordOffset a b ww i.val) ww := by
  rw [← CompilerTagCircuit.wordValue_readWord]
  congr 1
  funext bit
  simp only [List.getElem?_ofFn, dite_eq_left (rowWordOffset_in_tape a b rows columns ww tw
    i.val bit.val i.isLt bit.isLt), Option.getD_some]
  rfl

theorem tapeFillerSlot_value (a b rows columns ww tw : Nat)
    (x : Fin (publicTapeLength a b rows columns ww tw) → Bool)
    (i : Fin a) (j : Fin b) (k : Fin 256) :
    wordValue (x ∘ tapeFillerSlot a b rows columns ww tw i j k) =
      readWord (List.ofFn x) (fillerWordOffset b ww i.val j.val k.val) ww := by
  rw [← CompilerTagCircuit.wordValue_readWord]
  congr 1
  funext bit
  simp only [List.getElem?_ofFn, dite_eq_left (fillerWordOffset_in_tape a b rows columns ww tw
    i.val j.val k.val bit.val i.isLt j.isLt k.isLt bit.isLt), Option.getD_some]
  rfl

/-- Add one zero high bit, using the internally generated constant wire. -/
def tapeRowPadded (a b rows columns ww tw : Nat) (i : Fin rows) :
    Fin (ww+1) → Fin (publicTapeLength a b rows columns ww tw + 2) :=
  Fin.lastCases (KESelectorCircuit.zero _)
    (fun bit => (tapeRowSlot a b rows columns ww tw i bit).castAdd 2)

theorem tapeRowPadded_value (a b rows columns ww tw : Nat)
    (x : Fin (publicTapeLength a b rows columns ww tw) → Bool) (i : Fin rows) :
    wordValue (KESelectorCircuit.pinned x ∘ tapeRowPadded a b rows columns ww tw i) =
      readWord (List.ofFn x) (rowWordOffset a b ww i.val) ww := by
  rw [wordValue_last]
  simp only [Function.comp_def, tapeRowPadded, Fin.lastCases_last, Fin.lastCases_castSucc,
    KESelectorCircuit.pinned_zero, KESelectorCircuit.pinned_left, bitValue]
  exact tapeRowSlot_value a b rows columns ww tw x i

/-- The schedule is fixed by public dimensions, not by random row words. -/
def tapeRowOps (a b rows columns ww tw : Nat) (hr : 1 < rows) :
    List (RowOp (publicTapeLength a b rows columns ww tw + 2) rows ww) :=
  List.ofFn (fun i : Fin rows =>
    { target := i
      source := cyclicNext hr i
      scalar := tapeRowPadded a b rows columns ww tw i
      distinct := cyclicNext_ne hr i })

@[simp] theorem tapeRowOps_length (a b rows columns ww tw : Nat) (hr : 1 < rows) :
    (tapeRowOps a b rows columns ww tw hr).length = rows := by simp [tapeRowOps]

/-- Transport only row addresses, retaining the actual ring scalar. -/
def reindexStep {R I J : Type*} (e : I ≃ J) (s : RowShearStep R I) : RowShearStep R J where
  target := e s.target
  source := e s.source
  coeff := s.coeff
  distinct := fun h => s.distinct (e.injective h)

/-- The executable scalar source is literally the original raw compiler source. -/
theorem generated_rowSteps_eq {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (p.rawTapeLength N) → Bool) :
    p.rawRowSteps N (List.ofFn x) =
      (tapeRowOps (p.compilerParameters N).identityRows (p.compilerParameters N).fillerColumns
        (p.compilerParameters N).k (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)
        (p.generated_rows_gt_one N)).map
          (fun u => reindexStep (p.generatedRowLayout N).symm
            (u.step (Rq (p.compilerParameters N).q 256) (KESelectorCircuit.pinned x))) := by
  unfold PinnedProgram.rawRowSteps tapeRowOps
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, RowOp.step, reindexStep, tapeRowPadded_value]

/-- Filler input words reproduce the actual RawZ quotient element at every entry. -/
theorem generated_inputZ_eq {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (x : Fin (p.rawTapeLength N) → Bool) :
    inputZ (q := (p.compilerParameters N).q) (by decide)
      (tapeFillerSlot (p.compilerParameters N).identityRows (p.compilerParameters N).fillerColumns
        (p.compilerParameters N).k (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)) x =
      p.rawZ N (List.ofFn x) := by
  funext i j
  unfold inputZ PinnedProgram.rawZ
  congr 1
  funext k
  exact congrArg Int.ofNat (tapeFillerSlot_value _ _ _ _ _ _ x i j k)

end NuSeal.CompilerCompCircuit
