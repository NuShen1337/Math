import Theoretical.Hierarchy.Toda.TodaScanModel
import Theoretical.Hierarchy.Toda.TodaNetwork

namespace NPOracle.TodaExistential.Network

open UnboundedFormula ParityIsolation

variable {α : Type} {n k : Nat}

private theorem eq_bit (a b : Bool) : (!(a ^^ b)) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem scan_computes (start : Transcript k) (step : Fin n → Fin k → UnboundedFormula (α ⊕ Fin k))
    (finish : UnboundedFormula (Fin k)) (x : α → Bool) (rows : Fin (n + 1) → Transcript k)
    (hz : rows 0 = start)
    (hs : ∀ (i : Fin n) j, rows i.succ j = (step i j).eval (Sum.elim x (rows i.castSucc))) :
    (scan start step finish).Computes x (finish.eval (rows (Fin.last n))) := by
  refine ⟨fun p => rows p.1 p.2, fun u => ?_, ?_⟩
  · simp only [scan, eval_both, Bool.and_eq_true, eval_all, eval_agree, eval_input, eval_literal,
      Sum.elim_inr, place_eval, eq_bit]
    constructor
    · rintro ⟨h, g⟩
      funext ⟨i, j⟩
      induction i using Fin.induction generalizing j with
      | zero => exact (h j).trans (congrFun hz.symm j)
      | succ i ih =>
        have he : u ∘ (fun j => (i.castSucc, j)) = rows i.castSucc := funext ih
        exact (g i j).trans (by rw [he, ← hs])
    · rintro rfl
      exact ⟨congrFun hz, hs⟩
  · rw [scan, rename_inputs_eval]
    rfl

theorem scan_fits (start : Transcript k) (step : Fin n → Fin k → UnboundedFormula (α ⊕ Fin k))
    (finish : UnboundedFormula (Fin k)) {s b : Nat}
    (hs : ∀ i j, (step i j).size ≤ s) (hb : finish.size ≤ b) :
    (scan start step finish).Fits (1 + (1 + k * 9 + (1 + n * (1 + k * (7 + 2 * s)))) + b) := by
  simp only [Fits, scan, size_both, rename_inputs_size]
  refine ⟨(Nat.add_le_add_left (Nat.add_le_add ?_ ?_) _).trans (Nat.le_add_right _ _),
    hb.trans (Nat.le_add_left _ _)⟩
  · apply size_all_le
    intro j
    rw [size_agree, size_input, size_literal]
  · apply size_all_le
    intro i
    apply size_all_le
    intro j
    rw [size_agree, size_input, place, rename_inputs_size]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hs i j)) _

private def total {M : Type} [AddCommMonoid M] (f : Fin n → M) (i : Fin (n + 1)) : M :=
  ∑ j : Fin i.val, f (j.castLE (Nat.le_of_lt_succ i.isLt))

private theorem total_zero {M : Type} [AddCommMonoid M] (f : Fin n → M) : total f 0 = 0 := by
  exact Fin.sum_univ_zero (fun j : Fin 0 => f (j.castLE (Nat.zero_le n)))

private theorem total_next {M : Type} [AddCommMonoid M] (f : Fin n → M) (i : Fin n) :
    total f i.succ = total f i.castSucc + f i := by
  exact Fin.sum_univ_castSucc (fun j : Fin (i.val + 1) => f (j.castLE i.isLt))

private theorem total_last {M : Type} [AddCommMonoid M] (f : Fin n → M) :
    total f (Fin.last n) = ∑ i, f i := rfl

theorem votes_computes {r : Nat} (wire : Wires α (2 * r)) (x : α → Bool) :
    (votes wire).Computes x (majority (x ∘ wire)) := by
  let f (i : Fin (2 * r)) : Nat := if x (wire i) then 1 else 0
  let rows (i : Fin (2 * r + 1)) (j : Fin (r + 1)) := decide (j.val < total f i)
  unfold votes
  have hread : (input (Fin.last r)).eval (rows (Fin.last (2 * r))) = majority (x ∘ wire) := rfl
  rw [← hread]
  apply scan_computes
  · funext j
    simp [rows, total_zero]
  · intro i j
    simp only [rows, total_next, eval_select, eval_input, Sum.elim_inl, Sum.elim_inr]
    by_cases h : x (wire i) = true
    · induction j using Fin.cases <;> simp [f, h]
    · simp [f, h]

theorem votes_fits {r : Nat} (wire : Wires α (2 * r)) :
    (votes wire).Fits (1 + (1 + (r + 1) * 9 + (1 + 2 * r * (1 + (r + 1) * 23))) + 1) := by
  unfold votes
  refine scan_fits _ _ _ (s := 8) ?_ le_rfl
  intro i j
  induction j using Fin.cases <;> simp [size_select]

private theorem add_product (a b : ZMod 2) (z : Bool) :
    boolBit (a + b * fieldBit z) = (boolBit a ^^ (if boolBit b then z else false)) := by
  have h : ∀ (v w : Fin 2) (d : Bool),
      boolBit ((ZMod.finEquiv 2) v + (ZMod.finEquiv 2) w * fieldBit d) =
        (boolBit ((ZMod.finEquiv 2) v) ^^ (if boolBit ((ZMod.finEquiv 2) w) then d else false)) := by
    decide
  simpa only [RingEquiv.apply_symm_apply] using h ((ZMod.finEquiv 2).symm a) ((ZMod.finEquiv 2).symm b) z

private theorem bit_zero (a : ZMod 2) : (!boolBit a) = true ↔ a = 0 := by
  have h : ∀ v : Fin 2, (!boolBit ((ZMod.finEquiv 2) v)) = true ↔ (ZMod.finEquiv 2) v = 0 := by decide
  simpa only [RingEquiv.apply_symm_apply] using h ((ZMod.finEquiv 2).symm a)

private theorem padded_zero (m : Fin (n + 3)) (tape : Tape n m.val) (v : ParityIsolation.Vector n) :
    (∀ j, rowValue (paddedRow m tape j) v = 0) ↔ hashValue tape v = 0 := by
  constructor
  · intro h
    funext i
    simpa [paddedRow, i.isLt, hashValue] using h (i.castLE (Nat.le_of_lt_succ m.isLt))
  · intro h j
    unfold paddedRow
    split
    · exact congrFun h _
    · simp [rowValue]

theorem hash_computes (m : Fin (n + 3)) (tape : Tape n m.val) (wire : Wires α n) (x : α → Bool) :
    (hashTest m tape wire).Computes x (decide (hashValue tape (assignmentVector (x ∘ wire)) = 0)) := by
  let row := paddedRow m tape
  let term (j : Fin (n + 2)) (i : Fin n) := (row j).1 i * fieldBit (x (wire i))
  let rows (i : Fin (n + 1)) (j : Fin (n + 2)) := boolBit ((row j).2 + total (term j) i)
  have last (j) : rows (Fin.last n) j = boolBit (rowValue (row j) (assignmentVector (x ∘ wire))) := by
    rw [show rows (Fin.last n) j = boolBit ((row j).2 + total (term j) (Fin.last n)) from rfl,
      total_last, add_comm]
    rfl
  have hread : (UnboundedFormula.all fun j => .neg (.input j)).eval (rows (Fin.last n)) =
      decide (hashValue tape (assignmentVector (x ∘ wire)) = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [eval_all, eval_neg, eval_input, last, bit_zero, decide_eq_true_eq]
    exact padded_zero _ _ _
  rw [← hread, hashTest]
  apply scan_computes
  · funext j
    simp [rows, total_zero, row]
  · intro i j
    change boolBit ((row j).2 + total (term j) i.succ) = _
    rw [total_next, ← add_assoc, show term j i = (row j).1 i * fieldBit (x (wire i)) from rfl,
      add_product, eval_xor, eval_input]
    unfold row
    split <;> rfl

theorem hash_fits (m : Fin (n + 3)) (tape : Tape n m.val) (wire : Wires α n) :
    (hashTest m tape wire).Fits
      (1 + (1 + (n + 2) * 9 + (1 + n * (1 + (n + 2) * 25))) + (1 + (n + 2) * 2)) := by
  unfold hashTest
  refine scan_fits _ _ _ (s := 9) ?_ (size_all_le _ _ fun _ => le_rfl)
  intro i j
  split <;> simp [UnboundedFormula.xor]

end NPOracle.TodaExistential.Network
