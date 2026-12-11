import Theoretical.Compiler.CompilerMixing
import MathlibImports

/-!
# Public tape words and original tag-selection permutation

The sort is actual selection sort: repeatedly select the least remaining
(tag, original index). The tag/index key is injective even when tags collide.
No uniform-permutation assumption is used or needed for functional correctness.
-/
namespace NuSeal.Compiler

/-- Selection sort by repeatedly taking the smallest remaining element. -/
def selectionOrder {I : Type*} [LinearOrder I] (s : Finset I) : List I :=
  if h : s.Nonempty then
    s.min' h :: selectionOrder (s.erase (s.min' h))
  else []
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.min'_mem _ _)

theorem selectionOrder_eq_sort {I : Type*} [LinearOrder I] (s : Finset I) :
    selectionOrder s = s.sort (· ≤ ·) := by
  refine Finset.strongInductionOn s ?_
  intro s ih
  rw [selectionOrder]
  split_ifs with hs
  · have hm : s.min' hs ∈ s := Finset.min'_mem _ _
    rw [ih (s.erase (s.min' hs)) (Finset.erase_ssubset hm)]
    have hsort : s.sort (· ≤ ·) = s.min' hs :: (s.erase (s.min' hs)).sort (· ≤ ·) := by
      conv_lhs => rw [← Finset.insert_erase hm]
      apply Finset.sort_insert
      · intro b hb
        exact Finset.min'_le _ _ (Finset.mem_of_mem_erase hb)
      · exact Finset.notMem_erase _ _
    exact hsort.symm
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

theorem selectionOrder_sorted {I : Type*} [LinearOrder I] (s : Finset I) :
    List.Pairwise (· ≤ ·) (selectionOrder s) := by
  rw [selectionOrder_eq_sort]
  exact Finset.pairwise_sort _ _

theorem selectionOrder_nodup {I : Type*} [LinearOrder I] (s : Finset I) :
    (selectionOrder s).Nodup := by
  rw [selectionOrder_eq_sort]
  exact Finset.sort_nodup _ _

theorem selectionOrder_length {I : Type*} [LinearOrder I] (s : Finset I) :
    (selectionOrder s).length = s.card := by simp [selectionOrder_eq_sort]

theorem mem_selectionOrder {I : Type*} [LinearOrder I] (s : Finset I) (i : I) :
    i ∈ selectionOrder s ↔ i ∈ s := by simp [selectionOrder_eq_sort]

/-- Numeric lexicographic key, with the original index breaking all tag ties. -/
def tagKey {n : Nat} (tags : Fin n → Nat) (i : Fin n) : Nat := tags i * n + i.val

theorem tagKey_injective {n : Nat} (tags : Fin n → Nat) :
    Function.Injective (tagKey tags) := by
  intro i j h
  have hm := congrArg (fun a => a % n) h
  have hi := Nat.mod_eq_of_lt i.isLt
  have hj := Nat.mod_eq_of_lt j.isLt
  simp [tagKey, Nat.add_mod, hi, hj] at hm
  exact Fin.ext hm

theorem tagKey_le_iff {n : Nat} (tags : Fin n → Nat) (i j : Fin n) :
    tagKey tags i ≤ tagKey tags j ↔ tags i < tags j ∨ (tags i = tags j ∧ i.val ≤ j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  unfold tagKey
  constructor
  · intro h
    by_cases ht : tags i < tags j
    · exact Or.inl ht
    · right
      have he : tags i = tags j := by
        by_contra hne
        have hh : tags j + 1 ≤ tags i := by omega
        have hm := Nat.mul_le_mul_right n hh
        nlinarith
      exact ⟨he, by rw [he] at h; omega⟩
  · rintro (h | ⟨h, hh⟩)
    · have hm := Nat.mul_le_mul_right n h
      have hh : tags i + 1 ≤ tags j := h
      have hm := Nat.mul_le_mul_right n hh
      nlinarith
    · rw [h]
      omega

/-- Actual selection order under the public tag order. -/
def tagSelection {n : Nat} (tags : Fin n → Nat) : List (Fin n) :=
  letI : LinearOrder (Fin n) := LinearOrder.lift' (tagKey tags) (tagKey_injective tags)
  selectionOrder Finset.univ

theorem tagSelection_nodup {n : Nat} (tags : Fin n → Nat) : (tagSelection tags).Nodup := by
  let : LinearOrder (Fin n) := LinearOrder.lift' (tagKey tags) (tagKey_injective tags)
  exact selectionOrder_nodup Finset.univ

theorem tagSelection_length {n : Nat} (tags : Fin n → Nat) : (tagSelection tags).length = n := by
  let : LinearOrder (Fin n) := LinearOrder.lift' (tagKey tags) (tagKey_injective tags)
  exact (selectionOrder_length Finset.univ).trans (by simp)

theorem tagSelection_mem {n : Nat} (tags : Fin n → Nat) (i : Fin n) : i ∈ tagSelection tags := by
  let : LinearOrder (Fin n) := LinearOrder.lift' (tagKey tags) (tagKey_injective tags)
  exact (mem_selectionOrder Finset.univ i).mpr (Finset.mem_univ _)

theorem tagSelection_key_sorted {n : Nat} (tags : Fin n → Nat) :
    List.Pairwise (fun i j => tagKey tags i ≤ tagKey tags j) (tagSelection tags) :=
  @selectionOrder_sorted (Fin n)
    (LinearOrder.lift' (tagKey tags) (tagKey_injective tags)) Finset.univ

/-- A computable permutation, with inverse from the no-duplicates selection list. -/
def tagPermutation {n : Nat} (tags : Fin n → Nat) : Equiv.Perm (Fin n) :=
  (finCongr (tagSelection_length tags).symm).trans
    (List.Nodup.getEquivOfForallMemList (tagSelection tags)
      (tagSelection_nodup tags) (tagSelection_mem tags))

/-- Total little-endian public word parser; missing bits are zero. Actual
compiler tapes use exactly `publicTapeLength`, so no missing bit is consulted. -/
def readWord (bits : List Bool) (offset : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => readWord bits offset w + if bits[offset + w]?.getD false then 2 ^ w else 0

theorem readWord_lt (bits : List Bool) (offset width : Nat) :
    readWord bits offset width < 2 ^ width := by
  induction width with
  | zero => simp [readWord]
  | succ w ih =>
    simp only [readWord, pow_succ]
    split <;> omega

theorem readWord_locality (bits other : List Bool) (offset width : Nat)
    (h : ∀ i, i < width → bits[offset + i]?.getD false = other[offset + i]?.getD false) :
    readWord bits offset width = readWord other offset width := by
  induction width with
  | zero => rfl
  | succ w ih =>
    rw [readWord, readWord, ih (fun i hi => h i (by omega)), h w (by omega)]

/-- Original order: Z words, row scalar words, then all tags and sign bits. -/
def publicTapeLength (a b rows columns wordWidth tagWidth : Nat) : Nat :=
  256 * a * b * wordWidth + rows * wordWidth + columns * (tagWidth + 1)

def fillerWordOffset (b wordWidth row col coeff : Nat) : Nat :=
  ((row * b + col) * 256 + coeff) * wordWidth

def rowWordOffset (a b wordWidth row : Nat) : Nat :=
  256 * a * b * wordWidth + row * wordWidth

def tagWordOffset (a b rows wordWidth tagWidth col : Nat) : Nat :=
  256 * a * b * wordWidth + rows * wordWidth + col * tagWidth

def signBitOffset (a b rows columns wordWidth tagWidth col : Nat) : Nat :=
  256 * a * b * wordWidth + rows * wordWidth + columns * tagWidth + col

theorem blockOffset_lt (blocks width block bit : Nat)
    (hb : block < blocks) (hi : bit < width) : block * width + bit < blocks * width := by
  have hm := Nat.mul_le_mul_right width (show block + 1 ≤ blocks by omega)
  nlinarith

theorem fillerWordOffset_in_tape (a b rows columns wordWidth tagWidth row col coeff bit : Nat)
    (hr : row < a) (hc : col < b) (hk : coeff < 256) (hw : bit < wordWidth) :
    fillerWordOffset b wordWidth row col coeff + bit <
      publicTapeLength a b rows columns wordWidth tagWidth := by
  have hrc := blockOffset_lt a b row col hr hc
  have hk' := blockOffset_lt (a * b) 256 (row * b + col) coeff hrc hk
  have hw' := blockOffset_lt (a * b * 256) wordWidth
    ((row * b + col) * 256 + coeff) bit hk' hw
  unfold fillerWordOffset publicTapeLength
  nlinarith

theorem rowWordOffset_in_tape (a b rows columns wordWidth tagWidth row bit : Nat)
    (hr : row < rows) (hw : bit < wordWidth) :
    rowWordOffset a b wordWidth row + bit <
      publicTapeLength a b rows columns wordWidth tagWidth := by
  have h := blockOffset_lt rows wordWidth row bit hr hw
  unfold rowWordOffset publicTapeLength
  omega

theorem tagWordOffset_in_tape (a b rows columns wordWidth tagWidth col bit : Nat)
    (hc : col < columns) (hw : bit < tagWidth) :
    tagWordOffset a b rows wordWidth tagWidth col + bit <
      publicTapeLength a b rows columns wordWidth tagWidth := by
  have h := blockOffset_lt columns tagWidth col bit hc hw
  unfold tagWordOffset publicTapeLength
  nlinarith

theorem signBitOffset_in_tape (a b rows columns wordWidth tagWidth col : Nat)
    (hc : col < columns) :
    signBitOffset a b rows columns wordWidth tagWidth col <
      publicTapeLength a b rows columns wordWidth tagWidth := by
  unfold signBitOffset publicTapeLength
  nlinarith

/-- Parsed tags give the proven bijection for every raw tape, including ties. -/
def tapePermutation (bits : List Bool) (a b rows columns wordWidth tagWidth : Nat) :
    Equiv.Perm (Fin columns) :=
  tagPermutation (fun j => readWord bits
    (tagWordOffset a b rows wordWidth tagWidth j.val) tagWidth)

def tapeSigns (bits : List Bool) (a b rows columns wordWidth tagWidth : Nat) :
    Fin columns → Bool :=
  fun j => bits[signBitOffset a b rows columns wordWidth tagWidth j.val]?.getD false

end NuSeal.Compiler
