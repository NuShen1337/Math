import Theoretical.Machines.Circuits.FormulaWireBlockTMModel
import Theoretical.Machines.Core.ThresholdEncoding
import Mathlib.Tactic.Linarith

namespace NPOracle.FormulaWireBlockTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (start finish : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime step start (some finish) time)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (h : RunsIn x y p) (k : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) h k⟩

private theorem widen {x y : Cfg} {p q : Nat} (h : RunsIn x y p) (hp : p ≤ q) : RunsIn x y q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private theorem atom_bits {q : Nat} (wire : Fin q) (mask : Mask) :
    atomBits wire.val mask = encodeFormula (atom wire mask) := by
  rcases mask with _ | b
  · rfl
  · cases b <;> rfl

private theorem arguments_bits {q : Nat} (wire : Nat) (mask : List Mask) (fit : wire + mask.length ≤ q) :
    arguments wire mask = (List.finRange mask.length).flatMap (fun i =>
      encodeFormula (atom (⟨wire + i.val, by have := i.isLt; omega⟩ : Fin q) (mask.get i))) := by
  induction mask generalizing wire with
  | nil => rfl
  | cons b mask ih =>
    simp only [arguments, List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      Fin.val_zero, Nat.add_zero, List.get_cons_zero, Fin.val_succ]
    rw [ih (wire + 1) (by simp only [List.length_cons] at fit; omega)]
    rw [atom_bits (⟨wire, by have := fit; simp only [List.length_cons] at this; omega⟩ : Fin q) b]
    have index (i : Fin mask.length) :
        (⟨wire + 1 + i.val, by have := i.isLt; simp only [List.length_cons] at fit; omega⟩ : Fin q) =
          (⟨wire + (i.val + 1), by have := i.isLt; simp only [List.length_cons] at fit; omega⟩ : Fin q) :=
      Fin.ext (show wire + 1 + i.val = wire + (i.val + 1) by omega)
    simp only [index]
    rfl

theorem formula_bits {q : Nat} (wire : Nat) (mask : List Mask) (fit : wire + mask.length ≤ q) :
    formulaBits wire mask = encodeFormula (UnboundedFormula.all (n := mask.length) fun i =>
      atom (⟨wire + i.val, by have := i.isLt; omega⟩ : Fin q) (mask.get i)) := by
  unfold formulaBits
  rw [arguments_bits wire mask fit]
  rfl

private theorem all_cast {q m n : Nat} (length : m = n) (body : Fin n → UnboundedFormula (Fin q)) :
    UnboundedFormula.all (fun i : Fin m => body (Fin.cast length i)) = .all body := by
  subst n
  rfl

private theorem mask_bits {q n : Nat} (wire : Nat) (mask : Fin n → Mask) (fit : wire + n ≤ q) :
    formulaBits wire (List.ofFn mask) = encodeFormula (UnboundedFormula.all fun j : Fin n =>
      atom (⟨wire + j.val, by have := j.isLt; omega⟩ : Fin q) (mask j)) := by
  have len : (List.ofFn mask).length = n := List.length_ofFn
  have enough : wire + (List.ofFn mask).length ≤ q := by simpa only [len] using fit
  let body (j : Fin n) := atom (⟨wire + j.val, by have := j.isLt; omega⟩ : Fin q) (mask j)
  rw [formula_bits wire _ enough]
  have children : (fun i : Fin (List.ofFn mask).length =>
      atom (⟨wire + i.val, by have := i.isLt; omega⟩ : Fin q) ((List.ofFn mask).get i)) =
      fun i => body (Fin.cast len i) := by
    funext i
    have atIndex : (List.ofFn mask).get i = mask (Fin.cast len i) := List.getElem_ofFn i.isLt
    rw [atIndex]
    rfl
  rw [children, all_cast]

theorem prefix_bits {q n : Nat} (wire : Nat) (bound : Fin n → Bool) (pivot : Fin n) (fit : wire + n ≤ q) :
    formulaBits wire (prefixMask bound pivot) = encodeFormula (UnboundedFormula.all fun j : Fin n =>
      if j < pivot then
        if bound j then UnboundedFormula.input (⟨wire + j.val, by have := j.isLt; omega⟩ : Fin q)
        else .neg (.input ⟨wire + j.val, by have := j.isLt; omega⟩)
      else .literal true) := by
  rw [prefixMask, mask_bits wire _ fit]
  congr 1
  congr 1
  funext j
  by_cases before : j < pivot
  · cases bound j <;> simp [before, atom]
  · simp [before, atom]

theorem borrow_bits {q n : Nat} (wire : Nat) (pivot : Fin n) (fit : wire + n ≤ q) :
    formulaBits wire (borrowMask pivot) = encodeFormula (UnboundedFormula.borrow
      (fun j : Fin n => UnboundedFormula.input (⟨wire + j.val, by have := j.isLt; omega⟩ : Fin q)) pivot) := by
  rw [borrowMask, mask_bits wire _ fit]
  unfold UnboundedFormula.borrow
  congr 1
  congr 1
  funext j
  by_cases after : pivot < j <;> simp [after, atom]

local macro "wire_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, clear, jump, emit, indexNext, collect,
    TM2.step, TM2.stepAux, Function.update] <;> congr <;> funext k <;> cases k <;> rfl)

private theorem begin_step (s : Tapes) :
    step (ready .begin s) = some (ready .arity { s with reversed := false :: false :: true :: s.reversed }) := by
  wire_step

private theorem arity_bit (b : Mask) (s : Tapes) :
    step (ready .arity { s with mask := b :: s.mask }) =
      some (ready .arity { s with savedMask := b :: s.savedMask, reversed := true :: s.reversed }) := by wire_step

private theorem arity_end (s : Tapes) :
    step (ready .arity { s with mask := [] }) =
      some (ready .restoreMask { s with mask := [], reversed := false :: s.reversed }) := by wire_step

private theorem count_arity (mask : List Mask) (s : Tapes) :
    RunsIn (ready .arity { s with mask })
      (ready .restoreMask { s with
        mask := [], savedMask := mask.reverse ++ s.savedMask,
        reversed := false :: (List.replicate mask.length true ++ s.reversed) }) (mask.length + 1) := by
  induction mask generalizing s with
  | nil => exact one (arity_end s)
  | cons b mask ih =>
    have count : List.replicate mask.length true ++ true :: s.reversed =
        List.replicate (mask.length + 1) true ++ s.reversed := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have run := thenRun (one (arity_bit b { s with mask }))
      (ih { s with savedMask := b :: s.savedMask, reversed := true :: s.reversed })
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (mask.length + 1), count] using! run

private theorem saved_bit (b : Mask) (s : Tapes) :
    step (ready .restoreMask { s with savedMask := b :: s.savedMask }) =
      some (ready .restoreMask { s with mask := b :: s.mask }) := by wire_step

private theorem saved_end (s : Tapes) :
    step (ready .restoreMask { s with savedMask := [] }) =
      some (ready .field { s with savedMask := [] }) := by wire_step

private theorem restore_mask (mask : List Mask) (s : Tapes) :
    RunsIn (ready .restoreMask { s with savedMask := mask })
      (ready .field { s with savedMask := [], mask := mask.reverse ++ s.mask }) (mask.length + 1) := by
  induction mask generalizing s with
  | nil => exact one (saved_end s)
  | cons b mask ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (mask.length + 1)] using!
      thenRun (one (saved_bit b { s with savedMask := mask })) (ih { s with mask := b :: s.mask })

private theorem field_literal (s : Tapes) :
    step (ready .field { s with mask := none :: s.mask }) =
      some (ready .field { s with index := () :: s.index, reversed := true :: false :: false :: s.reversed }) := by
  wire_step

private def wireHeader (positive : Bool) : List Bool :=
  if positive then [false, true, false] else [false, true, true, false, true, false]

private theorem field_input (positive : Bool) (s : Tapes) :
    step (ready .field { s with mask := some positive :: s.mask }) =
      some (ready .wire { s with reversed := (wireHeader positive).reverse ++ s.reversed }) := by
  cases positive <;> unfold wireHeader <;> wire_step

private theorem field_end (s : Tapes) :
    step (ready .field { s with mask := [] }) = some (ready .finish { s with mask := [] }) := by wire_step

private theorem index_bit (s : Tapes) :
    step (ready .wire { s with index := () :: s.index }) =
      some (ready .wire { s with savedIndex := () :: s.savedIndex, reversed := true :: s.reversed }) := by wire_step

private theorem index_end (s : Tapes) :
    step (ready .wire { s with index := [] }) =
      some (ready .restoreWire { s with index := [], reversed := false :: s.reversed }) := by wire_step

private theorem count_index (n : Nat) (s : Tapes) :
    RunsIn (ready .wire { s with index := List.replicate n () })
      (ready .restoreWire { s with
        index := [], savedIndex := List.replicate n () ++ s.savedIndex,
        reversed := false :: (List.replicate n true ++ s.reversed) }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (index_end s)
  | succ n ih =>
    have first := one (index_bit { s with index := List.replicate n () })
    have run := thenRun first (ih { s with savedIndex := () :: s.savedIndex, reversed := true :: s.reversed })
    have units : List.replicate n () ++ () :: s.savedIndex = List.replicate (n + 1) () ++ s.savedIndex := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have bits : List.replicate n true ++ true :: s.reversed = List.replicate (n + 1) true ++ s.reversed := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1), units, bits] using! run

private theorem restore_bit (s : Tapes) :
    step (ready .restoreWire { s with savedIndex := () :: s.savedIndex }) =
      some (ready .restoreWire { s with index := () :: s.index }) := by wire_step

private theorem restore_end (s : Tapes) :
    step (ready .restoreWire { s with savedIndex := [] }) =
      some (ready .field { s with savedIndex := [], index := () :: s.index }) := by wire_step

private theorem restore_index (n : Nat) (s : Tapes) :
    RunsIn (ready .restoreWire { s with savedIndex := List.replicate n () })
      (ready .field { s with savedIndex := [], index := () :: (List.replicate n () ++ s.index) }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_end s)
  | succ n ih =>
    have first := one (restore_bit { s with savedIndex := List.replicate n () })
    have run := thenRun first (ih { s with index := () :: s.index })
    have units : List.replicate n () ++ () :: s.index = List.replicate (n + 1) () ++ s.index := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1), units] using! run

private theorem run_atom (wire : Nat) (mask : Mask) (s : Tapes) :
    RunsIn (ready .field { s with mask := mask :: s.mask, index := List.replicate wire (), savedIndex := [] })
      (ready .field { s with
        index := List.replicate (wire + 1) (), savedIndex := [], reversed := (atomBits wire mask).reverse ++ s.reversed })
      (2 * wire + 3) := by
  cases mask with
  | none =>
    exact widen (one (field_literal { s with index := List.replicate wire (), savedIndex := [] })) (by omega)
  | some positive =>
    let frame : Tapes := { s with index := List.replicate wire (), savedIndex := [] }
    let emitted := (wireHeader positive).reverse ++ s.reversed
    have first := one (field_input positive frame)
    have move := count_index wire { frame with reversed := emitted }
    have clean := restore_index wire { frame with
      index := [], reversed := false :: (List.replicate wire true ++ emitted) }
    simp only [frame, List.append_nil] at first move clean
    have run := thenRun first (thenRun move clean)
    have reversed : (atomBits wire (some positive)).reverse ++ s.reversed =
        false :: (List.replicate wire true ++ emitted) := by
      cases positive <;> simp [atomBits, wireHeader, unary, emitted, List.reverse_append, List.append_assoc]
    have time : 1 + (wire + 1 + (wire + 1)) = 2 * wire + 3 := by omega
    simpa only [List.replicate_succ, reversed, time] using! run

private theorem run_fields (wire : Nat) (mask : List Mask) (s : Tapes) :
    RunsIn (ready .field { s with mask, index := List.replicate wire (), savedIndex := [] })
      (ready .finish { s with
        mask := [], index := List.replicate (wire + mask.length) (), savedIndex := [],
        reversed := (arguments wire mask).reverse ++ s.reversed })
      (mask.length * (2 * (wire + mask.length) + 3) + 1) := by
  induction mask generalizing wire s with
  | nil =>
    simpa only [List.length_nil, Nat.add_zero, Nat.zero_mul, Nat.zero_add, arguments, List.reverse_nil, List.nil_append] using!
      one (field_end { s with index := List.replicate wire (), savedIndex := [] })
  | cons b mask ih =>
    have first := run_atom wire b { s with mask }
    have rest := ih (wire + 1) { s with reversed := (atomBits wire b).reverse ++ s.reversed }
    have run := thenRun first rest
    have index : wire + 1 + mask.length = wire + (mask.length + 1) := by omega
    simp only [index] at run
    refine widen (p := (2 * wire + 3) + (mask.length * (2 * (wire + (mask.length + 1)) + 3) + 1)) ?_ ?_
    · simpa only [List.length_cons, arguments, List.reverse_append, List.append_assoc] using! run
    · rw [List.length_cons, Nat.add_mul mask.length 1, Nat.one_mul]
      omega

private theorem finish_bit (b : Bool) (s : Tapes) :
    step (ready .finish { s with reversed := b :: s.reversed }) =
      some (ready .finish { s with output := b :: s.output }) := by wire_step

private theorem finish_end (s : Tapes) :
    step (ready .finish { s with reversed := [] }) = some (config none clear { s with reversed := [] }) := by wire_step

private theorem reverse_bits (word : List Bool) (s : Tapes) :
    RunsIn (ready .finish { s with reversed := word })
      (config none clear { s with reversed := [], output := word.reverse ++ s.output }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (finish_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (finish_bit b { s with reversed := word })) (ih { s with output := b :: s.output })

private theorem arguments_length (wire : Nat) (mask : List Mask) :
    (arguments wire mask).length ≤ mask.length * (wire + mask.length + 7) := by
  induction mask generalizing wire with
  | nil => simp [arguments]
  | cons b mask ih =>
    have one : (atomBits wire b).length ≤ wire + 7 := by
      rcases b with _ | p
      · simp [atomBits]
      · cases p <;> simp [atomBits, unary_length]
    have more := ih (wire + 1)
    simp only [arguments, List.length_cons, List.length_append]
    rw [Nat.add_mul mask.length 1, Nat.one_mul, ← show wire + 1 + mask.length = wire + (mask.length + 1) by omega]
    omega

/-- Emit the encoded conjunction and advance the wire counter by its arity. -/
theorem run_block (wire : Nat) (mask : List Mask) :
    Nonempty (EvalsToInTime machine.step (start wire mask) (some (final wire mask)) (timeBound wire mask.length)) ∧
      machine.step (final wire mask) = none := by
  let startTapes : Tapes := { mask, index := List.replicate wire () }
  let head := false :: (List.replicate mask.length true ++ [false, false, true])
  have first := one (begin_step startTapes)
  have arity := count_arity mask { startTapes with reversed := [false, false, true] }
  have restore := restore_mask mask.reverse { startTapes with mask := [], reversed := head }
  have fields := run_fields wire mask { startTapes with reversed := head }
  have reverse := reverse_bits (formulaBits wire mask).reverse { index := List.replicate (wire + mask.length) () }
  simp only [startTapes, head, List.append_nil, List.reverse_reverse, List.length_reverse] at first arity restore fields reverse
  have combined := thenRun first (thenRun arity (thenRun restore fields))
  have header : (formulaBits wire mask).reverse = (arguments wire mask).reverse ++ head := by
    simp [formulaBits, unary, head, List.reverse_append, List.append_assoc]
  have enter : RunsIn (start wire mask)
      (ready .finish { index := List.replicate (wire + mask.length) (), reversed := (formulaBits wire mask).reverse })
      (1 + (mask.length + 1 + (mask.length + 1 + (mask.length * (2 * (wire + mask.length) + 3) + 1)))) := by
    simpa only [start, header, head] using! combined
  have run := thenRun enter reverse
  change RunsIn _ (final wire mask) _ at run
  refine ⟨widen run ?_, rfl⟩
  have len := arguments_length wire mask
  simp only [timeBound, formulaBits, List.length_append, unary_length, List.length_cons, List.length_nil]
  nlinarith only [len, Nat.zero_le (mask.length ^ 2), Nat.zero_le (wire * mask.length)]

@[simp] theorem buildMask_length (mode : MaskMode) (cut : Nat) (word : List Bool) :
    (buildMask mode cut word).length = word.length := by
  simp only [buildMask, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

private theorem buildMask_ofFn {n : Nat} (mode : MaskMode) (cut : Nat) (bound : Fin n → Bool) (fit : cut ≤ n) :
    buildMask mode cut (List.ofFn bound) = List.ofFn (fun i => mode.entry (decide (i.val < cut)) (bound i)) := by
  apply List.ext_getElem
  · simp
  · intro j _ hj
    have idx : j < n := by simpa using hj
    have before : ((List.ofFn bound).take cut |>.map (mode.entry true)).length = cut := by simp [List.length_take, fit]
    by_cases h : j < cut
    · simp only [buildMask, List.getElem_append_left (by rw [before]; exact h),
        List.getElem_map, List.getElem_take, List.getElem_ofFn, h, decide_true]
    · have after : ((List.ofFn bound).take cut |>.map (mode.entry true)).length ≤ j :=
        before.le.trans (Nat.le_of_not_gt h)
      simp only [buildMask, List.getElem_append_right after, before,
        List.getElem_map, List.getElem_drop, List.getElem_ofFn, h, decide_false]
      have same : (⟨cut + (j - cut), by omega⟩ : Fin n) = ⟨j, idx⟩ := Fin.ext (by
        change cut + (j - cut) = j
        omega)
      rw [same]

theorem buildMask_prefix {n : Nat} (bound : Fin n → Bool) (pivot : Fin n) :
    buildMask .prefix pivot.val (List.ofFn bound) = prefixMask bound pivot := by
  rw [buildMask_ofFn .prefix _ bound pivot.isLt.le]
  unfold prefixMask
  congr 1
  funext j
  by_cases h : j < pivot
  · simp [MaskMode.entry, show j.val < pivot.val from h, h]
  · simp [MaskMode.entry, show ¬ j.val < pivot.val from h, h]

theorem buildMask_borrow {n : Nat} (bound : Fin n → Bool) (pivot : Fin n) :
    buildMask .borrow (pivot.val + 1) (List.ofFn bound) = borrowMask pivot := by
  rw [buildMask_ofFn .borrow _ bound (by have := pivot.isLt; omega)]
  unfold borrowMask
  congr 1
  funext j
  by_cases h : pivot < j
  · have bound : ¬ j.val < pivot.val + 1 := by change pivot.val < j.val at h; omega
    simp [MaskMode.entry, bound, h]
  · have bound : j.val < pivot.val + 1 := by change ¬ pivot.val < j.val at h; omega
    simp [MaskMode.entry, bound, h]

private theorem front_bit (mode : MaskMode) (b : Bool) (s : Tapes) :
    step (ready (.collectFront mode) { s with cut := () :: s.cut, bound := b :: s.bound }) =
      some (ready (.collectFront mode) { s with savedMask := mode.entry true b :: s.savedMask }) := by wire_step

private theorem front_end (mode : MaskMode) (s : Tapes) :
    step (ready (.collectFront mode) { s with cut := [] }) =
      some (ready (.collectBack mode) { s with cut := [] }) := by wire_step

private theorem collect_front (mode : MaskMode) (head : List Bool) (s : Tapes) :
    RunsIn (ready (.collectFront mode) { s with bound := head ++ s.bound, cut := List.replicate head.length () })
      (ready (.collectBack mode) { s with cut := [], savedMask := (head.map (mode.entry true)).reverse ++ s.savedMask })
      (head.length + 1) := by
  induction head generalizing s with
  | nil => exact one (front_end mode s)
  | cons b head ih =>
    have first := one (front_bit mode b { s with bound := head ++ s.bound, cut := List.replicate head.length () })
    have run := thenRun first (ih { s with savedMask := mode.entry true b :: s.savedMask })
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_comm 1 (head.length + 1)] using! run

private theorem back_bit (mode : MaskMode) (b : Bool) (s : Tapes) :
    step (ready (.collectBack mode) { s with bound := b :: s.bound }) =
      some (ready (.collectBack mode) { s with savedMask := mode.entry false b :: s.savedMask }) := by wire_step

private theorem back_end (mode : MaskMode) (s : Tapes) :
    step (ready (.collectBack mode) { s with bound := [] }) =
      some (ready .beginMask { s with bound := [] }) := by wire_step

private theorem collect_back (mode : MaskMode) (tail : List Bool) (s : Tapes) :
    RunsIn (ready (.collectBack mode) { s with bound := tail })
      (ready .beginMask { s with bound := [], savedMask := (tail.map (mode.entry false)).reverse ++ s.savedMask })
      (tail.length + 1) := by
  induction tail generalizing s with
  | nil => exact one (back_end mode s)
  | cons b tail ih =>
    have run := thenRun (one (back_bit mode b { s with bound := tail }))
      (ih { s with savedMask := mode.entry false b :: s.savedMask })
    simpa only [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (tail.length + 1)] using! run

private theorem begin_mask_bit (b : Mask) (s : Tapes) :
    step (ready .beginMask { s with savedMask := b :: s.savedMask }) =
      some (ready .beginMask { s with mask := b :: s.mask }) := by wire_step

private theorem begin_mask_end (s : Tapes) :
    step (ready .beginMask { s with savedMask := [] }) =
      some (ready .begin { s with savedMask := [] }) := by wire_step

private theorem set_mask (word : List Mask) (s : Tapes) :
    RunsIn (ready .beginMask { s with savedMask := word })
      (ready .begin { s with savedMask := [], mask := word.reverse ++ s.mask }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (begin_mask_end s)
  | cons b word ih =>
    have run := thenRun (one (begin_mask_bit b { s with savedMask := word })) (ih { s with mask := b :: s.mask })
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using! run

private theorem prepare_mask (mode : MaskMode) (wire cut : Nat) (word : List Bool) (fit : cut ≤ word.length) :
    RunsIn (startMasked mode wire cut word) (start wire (buildMask mode cut word)) (2 * word.length + 3) := by
  let head := word.take cut
  let tail := word.drop cut
  let base : Tapes := { index := List.replicate wire () }
  have headLen : head.length = cut := List.length_take_of_le fit
  have whole : head ++ tail = word := List.take_append_drop _ _
  have split : head.length + tail.length = word.length := by rw [← List.length_append, whole]
  have raw := collect_front mode head { base with bound := tail }
  have tailRun := collect_back mode tail { base with savedMask := (head.map (mode.entry true)).reverse }
  have restore := set_mask (buildMask mode cut word).reverse base
  simp only [base, List.append_nil] at raw tailRun restore
  rw [headLen, whole] at raw
  have reversed : (tail.map (mode.entry false)).reverse ++ (head.map (mode.entry true)).reverse =
      (buildMask mode cut word).reverse := by simp only [buildMask, List.reverse_append, head, tail]
  rw [reversed] at tailRun
  rw [List.reverse_reverse, List.length_reverse, buildMask_length] at restore
  have all := thenRun raw (thenRun tailRun restore)
  have clock : cut + 1 + (tail.length + 1 + (word.length + 1)) = 2 * word.length + 3 := by omega
  simpa only [startMasked, start, clock] using! all

/-- Form the mask from a raw word and a unary cut, then emit its encoded
conjunction on the same finite machine. -/
theorem run_masked (mode : MaskMode) (wire cut : Nat) (word : List Bool) (fit : cut ≤ word.length) :
    Nonempty (EvalsToInTime machine.step (startMasked mode wire cut word)
      (some (final wire (buildMask mode cut word))) (maskedTime wire word.length)) ∧
      machine.step (final wire (buildMask mode cut word)) = none := by
  obtain ⟨encode, halt⟩ := run_block wire (buildMask mode cut word)
  rw [buildMask_length] at encode
  exact ⟨thenRun (prepare_mask mode wire cut word fit) encode, halt⟩

theorem run_prefix {q n : Nat} (wire : Nat) (bound : Fin n → Bool) (pivot : Fin n) (fit : wire + n ≤ q) :
    ∃ c, Nonempty (EvalsToInTime machine.step (startMasked .prefix wire pivot.val (List.ofFn bound))
        (some c) (maskedTime wire n)) ∧ machine.step c = none ∧
      c.stk .output = encodeFormula (UnboundedFormula.all fun j : Fin n =>
        if j < pivot then
          if bound j then UnboundedFormula.input (⟨wire + j.val, by have := j.isLt; omega⟩ : Fin q)
          else .neg (.input ⟨wire + j.val, by have := j.isLt; omega⟩)
        else .literal true) := by
  obtain ⟨run, halt⟩ := run_masked .prefix wire pivot.val (List.ofFn bound) (by simp)
  rw [List.length_ofFn, buildMask_prefix] at run
  rw [buildMask_prefix] at halt
  exact ⟨_, run, halt, prefix_bits wire bound pivot fit⟩

theorem run_borrow {q n : Nat} (wire : Nat) (bound : Fin n → Bool) (pivot : Fin n) (fit : wire + n ≤ q) :
    ∃ c, Nonempty (EvalsToInTime machine.step (startMasked .borrow wire (pivot.val + 1) (List.ofFn bound))
        (some c) (maskedTime wire n)) ∧ machine.step c = none ∧
      c.stk .output = encodeFormula (UnboundedFormula.borrow
        (fun j : Fin n => UnboundedFormula.input (⟨wire + j.val, by have := j.isLt; omega⟩ : Fin q)) pivot) := by
  obtain ⟨run, halt⟩ := run_masked .borrow wire (pivot.val + 1) (List.ofFn bound)
    (by rw [List.length_ofFn]; exact pivot.isLt)
  rw [List.length_ofFn, buildMask_borrow] at run
  rw [buildMask_borrow] at halt
  exact ⟨_, run, halt, borrow_bits wire pivot fit⟩

end NPOracle.FormulaWireBlockTM
