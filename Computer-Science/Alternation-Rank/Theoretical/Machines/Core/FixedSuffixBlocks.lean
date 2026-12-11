import Theoretical.Machines.Core.FixedSuffixGenerator
import Theoretical.Hierarchy.Advice.AdaptiveSATRowSelect

namespace NPOracle.FixedSuffixSelectTM

open AdaptiveSATBlocks

def blockMask {copies : Nat} (width : Nat) (i : Fin copies) : List Bool :=
  List.replicate ((copies - (i.val + 1)) * width) false ++
    List.replicate width true ++ List.replicate (i.val * width) false

theorem blockMask_length {copies : Nat} (width : Nat) (i : Fin copies) :
    (blockMask width i).length = copies * width := by
  have split : copies - (i.val + 1) + 1 + i.val = copies := by have := i.isLt; omega
  have times := congrArg (fun n : Nat => n * width) split
  simpa only [blockMask, List.length_append, List.length_replicate, Nat.add_mul, Nat.one_mul] using times

private theorem flatten_equal_width (width : Nat) (rows : List (List Bool)) (size : ∀ r ∈ rows, r.length = width) :
    rows.flatten.length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have sizeRow := size row List.mem_cons_self
    have sizeRest := ih (by
      intro r member
      exact size r (List.mem_cons_of_mem row member))
    simp only [List.flatten_cons, List.length_append, List.length_cons, sizeRow, sizeRest, Nat.succ_mul, Nat.add_comm]

theorem select_packed_block {copies width : Nat} (bits : Transcript (copies * width)) (i : Fin copies) (front : List Bool) :
    selectSuffix (blockMask width i) (front ++ List.ofFn bits) =
      front ++ List.ofFn (readTable bits i) := by
  let rows := List.ofFn fun j : Fin copies => List.ofFn (readTable bits j)
  let left := rows.take i.val
  let right := rows.drop (i.val + 1)
  have valid : i.val < rows.length := by simpa only [rows, List.length_ofFn] using i.isLt
  have cell : rows[i.val] = List.ofFn (readTable bits i) := by simp [rows]
  have split : rows = left ++ List.ofFn (readTable bits i) :: right := by
    have sep := List.take_append_drop i.val rows
    rw [List.drop_eq_getElem_cons valid, cell] at sep
    exact sep.symm
  have packed := congrArg List.flatten split
  simp only [List.flatten_append, List.flatten_cons] at packed
  have size (row : List Bool) (h : row ∈ rows) : row.length = width := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact List.length_ofFn
  have lWidth := flatten_equal_width width left (by intro a ha; exact size a ((List.take_sublist _ _).subset ha))
  have rWidth := flatten_equal_width width right (by intro a ha; exact size a ((List.drop_sublist _ _).subset ha))
  have leftLength : left.length = i.val := by simp [left, rows]
  have rightLength : right.length = copies - (i.val + 1) := by simp [right, rows]
  have selected := select_middle_block front left.flatten (List.ofFn (readTable bits i)) right.flatten
  rw [lWidth, rWidth, leftLength, rightLength, List.length_ofFn] at selected
  simp only [List.append_assoc] at selected
  rw [← packed] at selected
  rw [AdaptiveSATRowSelect.table_as_rows]
  simpa only [blockMask, rows, List.append_assoc] using selected

private theorem select_reversed_split (rightBits rightMask leftBits leftMask : List Bool)
    (same : rightBits.length = rightMask.length) :
    selectReversed (rightMask ++ leftMask) (rightBits ++ leftBits) =
      selectReversed rightMask rightBits ++ selectReversed leftMask leftBits := by
  induction rightBits generalizing rightMask with
  | nil =>
    have empty := List.length_eq_zero_iff.mp same.symm
    subst rightMask
    rfl
  | cons b bits ih =>
    cases rightMask with
    | nil => cases same
    | cons k mask =>
      have equal : bits.length = mask.length := Nat.succ.inj same
      cases k <;> simp [selectReversed, ih mask equal]

theorem select_consecutive_masks (leftMask rightMask left right : List Bool) (same : right.length = rightMask.length) :
    selectSuffix (rightMask ++ leftMask) (left ++ right) =
      selectSuffix leftMask left ++ selectSuffix rightMask right := by
  have len : right.reverse.length = rightMask.length := by simpa only [List.length_reverse] using same
  simp only [selectSuffix, List.reverse_append, select_reversed_split right.reverse rightMask left.reverse leftMask len]

theorem select_two_packed_blocks {copies coinWidth slotWidth : Nat}
    (coins : Transcript (copies * coinWidth)) (answers : Transcript (copies * slotWidth)) (i : Fin copies)
    (front : List Bool) :
    selectSuffix (blockMask slotWidth i ++ blockMask coinWidth i)
        (front ++ List.ofFn coins ++ List.ofFn answers) =
      front ++ List.ofFn (readTable coins i) ++ List.ofFn (readTable answers i) := by
  have len : (List.ofFn answers).length = (blockMask slotWidth i).length := by
    rw [List.length_ofFn, blockMask_length]
  have selected := select_packed_block answers i []
  simp only [List.nil_append] at selected
  rw [select_consecutive_masks _ _ _ _ len, select_packed_block, selected]

end NPOracle.FixedSuffixSelectTM
