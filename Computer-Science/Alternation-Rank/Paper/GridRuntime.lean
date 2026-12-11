import Paper.GridRuntimeModel
import Paper.GridCost
import Paper.ComponentLayout
import Theoretical.Machines.BitOracle.BitTableSearch
import Paper.CompleteNegative

open scoped BigOperators

namespace NPOracle.ComponentGrid.Runtime

open Turing BitEmit SATQueryCertificate ThresholdEncoding TodaExistential.Timed

/-! ### Mixed-radix indexing and topological order -/

section MixedRadix

variable {s : Nat}

@[simp] theorem gridSize_pos (a : Point (Fin s)) : 0 < gridSize s a :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

@[simp] theorem partialSize_zero (a : Point (Fin s)) : partialSize a 0 = 1 := by
  simp [partialSize]

theorem partialSize_succ (a : Point (Fin s)) {m : Nat} (hm : m < s) :
    partialSize a (m + 1) = partialSize a m * (a ⟨m, hm⟩ + 1) := by
  let i₀ : Fin s := ⟨m, hm⟩
  unfold partialSize
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [i₀, Nat.lt_succ_self, ite_true, lt_irrefl, ite_false, one_mul,
    mul_comm (a ⟨m, hm⟩ + 1)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j.val ≠ m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : j.val < m + 1 ↔ j.val < m := by omega
  simp only [hiff]

theorem partialSize_eq_gridSize (a : Point (Fin s)) {m : Nat} (hm : s ≤ m) :
    partialSize a m = gridSize s a :=
  Finset.prod_congr rfl fun j _ => ite_eq_left (Nat.lt_of_lt_of_le j.isLt hm)

theorem partialSize_pos (a : Point (Fin s)) (m : Nat) : 0 < partialSize a m :=
  Finset.prod_pos fun _ _ => by split <;> omega

@[simp] theorem stride_pos (a : Point (Fin s)) (i : Fin s) : 0 < stride a i :=
  partialSize_pos a i.val

theorem partialSize_dvd_of_le (a : Point (Fin s)) {m n : Nat} (hmn : m ≤ n) :
    partialSize a m ∣ partialSize a n := by
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  by_cases hm : j.val < m
  · simp [hm, Nat.lt_of_lt_of_le hm hmn]
  · simp [hm]

theorem partialSize_le_gridSize (a : Point (Fin s)) (m : Nat) :
    partialSize a m ≤ gridSize s a := by
  refine Nat.le_of_dvd (gridSize_pos a) ?_
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  split <;> simp

theorem stride_mul_succ_dvd (a : Point (Fin s)) {i j : Fin s} (hij : i.val < j.val) :
    stride a i * (a i + 1) ∣ stride a j := by
  unfold stride
  rw [← partialSize_succ a i.isLt]
  exact partialSize_dvd_of_le a hij

private def prefixEncode (a : Point (Fin s)) (c : Memo.Cell a) (m : Nat) : Nat :=
  ∑ i : Fin s, if i.val < m then (c i).val * stride a i else 0

private theorem prefixEncode_zero (a : Point (Fin s)) (c : Memo.Cell a) :
    prefixEncode a c 0 = 0 := by
  simp [prefixEncode]

private theorem prefixEncode_succ (a : Point (Fin s)) (c : Memo.Cell a) {m : Nat} (hm : m < s) :
    prefixEncode a c (m + 1) = prefixEncode a c m + (c ⟨m, hm⟩).val * stride a ⟨m, hm⟩ := by
  let i₀ : Fin s := ⟨m, hm⟩
  unfold prefixEncode
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [i₀, Nat.lt_succ_self, ite_true, lt_irrefl, ite_false, zero_add,
    add_comm ((c ⟨m, hm⟩).val * stride a ⟨m, hm⟩)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : j.val < m + 1 ↔ j.val < m := by omega
  simp only [hiff]

private theorem prefixEncode_full (a : Point (Fin s)) (c : Memo.Cell a) :
    prefixEncode a c s = encodeCell a c :=
  Finset.sum_congr rfl fun j _ => ite_eq_left j.isLt

private theorem prefixEncode_lt (a : Point (Fin s)) (c : Memo.Cell a) :
    ∀ m, m ≤ s → prefixEncode a c m < partialSize a m
  | 0, _ => by simp [prefixEncode_zero, partialSize_zero]
  | m + 1, hm => by
    have hlt : m < s := by omega
    rw [prefixEncode_succ a c hlt, partialSize_succ a hlt]
    have ih := prefixEncode_lt a c m (by omega)
    have hc : (c ⟨m, hlt⟩).val + 1 ≤ a ⟨m, hlt⟩ + 1 := (c ⟨m, hlt⟩).isLt
    change prefixEncode a c m + (c ⟨m, hlt⟩).val * partialSize a m < _
    have h1 : prefixEncode a c m + (c ⟨m, hlt⟩).val * partialSize a m <
        ((c ⟨m, hlt⟩).val + 1) * partialSize a m := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : ((c ⟨m, hlt⟩).val + 1) * partialSize a m ≤
        partialSize a m * (a ⟨m, hlt⟩ + 1) := by
      rw [Nat.mul_comm (partialSize a m)]
      exact Nat.mul_le_mul_right _ hc
    exact Nat.lt_of_lt_of_le h1 h2

theorem encodeCell_lt (a : Point (Fin s)) (c : Memo.Cell a) :
    encodeCell a c < gridSize s a := by
  rw [← prefixEncode_full, ← partialSize_eq_gridSize a le_rfl]
  exact prefixEncode_lt a c s le_rfl

private theorem mod_mul_split (k d r : Nat) :
    k % d + k / d % r * d = k % (d * r) := by
  by_cases hd : d = 0
  · subst hd; simp
  by_cases hr : r = 0
  · subst hr
    simp only [Nat.mod_zero, Nat.mul_zero]
    rw [Nat.mul_comm]
    exact Nat.mod_add_div k d
  have hdr : 0 < d * r := Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hr)
  have h1 : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
  have h2 : k / d = r * (k / d / r) + k / d % r := (Nat.div_add_mod (k / d) r).symm
  have hlt1 : k % d < d := Nat.mod_lt k (Nat.pos_of_ne_zero hd)
  have hlt2 : k / d % r < r := Nat.mod_lt (k / d) (Nat.pos_of_ne_zero hr)
  have hlt : k % d + k / d % r * d < d * r := by
    have ha : k % d + k / d % r * d < (k / d % r + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hb : (k / d % r + 1) * d ≤ d * r := by
      rw [Nat.mul_comm d r]; exact Nat.mul_le_mul_right d hlt2
    exact Nat.lt_of_lt_of_le ha hb
  have heq : k = (k % d + k / d % r * d) + (d * r) * (k / d / r) := by
    calc k = d * (r * (k / d / r) + k / d % r) + k % d := by rw [← h2, ← h1]
      _ = (k % d + k / d % r * d) + (d * r) * (k / d / r) := by ring
  conv_rhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem prefixEncode_decode (a : Point (Fin s)) (k : Nat) :
    ∀ m, m ≤ s → prefixEncode a (decodeCell a k) m = k % partialSize a m
  | 0, _ => by simp [prefixEncode_zero, partialSize_zero, Nat.mod_one]
  | m + 1, hm => by
    have hlt : m < s := by omega
    rw [prefixEncode_succ a _ hlt, partialSize_succ a hlt, prefixEncode_decode a k m (by omega)]
    exact mod_mul_split k (partialSize a m) (a ⟨m, hlt⟩ + 1)

theorem encodeCell_decodeCell_mod (a : Point (Fin s)) (k : Nat) :
    encodeCell a (decodeCell a k) = k % gridSize s a := by
  rw [← prefixEncode_full, ← partialSize_eq_gridSize a le_rfl]
  exact prefixEncode_decode a k s le_rfl

theorem encodeCell_decodeCell (a : Point (Fin s)) {k : Nat} (hk : k < gridSize s a) :
    encodeCell a (decodeCell a k) = k := by
  rw [encodeCell_decodeCell_mod, Nat.mod_eq_of_lt hk]

theorem decodeCell_encodeCell (a : Point (Fin s)) (c : Memo.Cell a) :
    decodeCell a (encodeCell a c) = c := by
  funext i
  apply Fin.ext
  let lo := prefixEncode a c i.val
  let hi := ∑ j : Fin s, if i.val < j.val then (c j).val * stride a j else 0
  have hsplit : encodeCell a c = lo + (c i).val * stride a i + hi := by
    have h1 : encodeCell a c = prefixEncode a c (i.val + 1) + hi := by
      unfold encodeCell prefixEncode hi
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < i.val + 1
      · have hnot : ¬ i.val < j.val := by omega
        simp [hj, hnot]
      · have hgt : i.val < j.val := by omega
        simp [hj, hgt]
    rw [h1, prefixEncode_succ a c i.isLt]
  have hdvd : stride a i * (a i + 1) ∣ hi := by
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hj : i.val < j.val
    · rw [ite_eq_left hj]
      exact dvd_mul_of_dvd_right (stride_mul_succ_dvd a hj) _
    · simp [hj]
  obtain ⟨q, hq⟩ := hdvd
  have hlo : lo < stride a i := prefixEncode_lt a c i.val (Nat.le_of_lt i.isLt)
  have hd : 0 < stride a i := stride_pos a i
  have hrew : encodeCell a c = lo + ((c i).val + (a i + 1) * q) * stride a i := by
    rw [hsplit, hq]; ring
  change (encodeCell a c / stride a i) % (a i + 1) = (c i).val
  rw [hrew, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c i).isLt]

/-- Explicit mixed-radix bijection between grid cells and `Fin (gridSize s a)`. -/
def cellEquiv (a : Point (Fin s)) : Memo.Cell a ≃ Fin (gridSize s a) where
  toFun c := ⟨encodeCell a c, encodeCell_lt a c⟩
  invFun k := decodeCell a k.val
  left_inv := decodeCell_encodeCell a
  right_inv k := Fin.ext (encodeCell_decodeCell a k.isLt)

theorem decodeCell_zero (a : Point (Fin s)) : decodeCell a 0 = fun _ => 0 := by
  funext i
  apply Fin.ext
  simp [decodeCell]

private theorem prefixEncode_last (a : Point (Fin s)) :
    ∀ m, m ≤ s → prefixEncode a (Memo.last a) m + 1 = partialSize a m
  | 0, _ => by simp [prefixEncode_zero, partialSize_zero]
  | m + 1, hm => by
    have hlt : m < s := by omega
    rw [prefixEncode_succ a _ hlt, partialSize_succ a hlt]
    have ih := prefixEncode_last a m (by omega)
    change prefixEncode a (Memo.last a) m + a ⟨m, hlt⟩ * partialSize a m + 1 = _
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (partialSize a m), ← ih]
    omega

theorem encodeCell_last (a : Point (Fin s)) :
    encodeCell a (Memo.last a) = gridSize s a - 1 := by
  have h := prefixEncode_last a s le_rfl
  rw [prefixEncode_full, partialSize_eq_gridSize a le_rfl] at h
  omega

theorem decodeCell_last (a : Point (Fin s)) :
    decodeCell a (gridSize s a - 1) = Memo.last a := by
  rw [← encodeCell_last, decodeCell_encodeCell]

theorem encodeCell_prev (a : Point (Fin s)) (x : Memo.Cell a) (i : Fin s)
    (hi : 0 < (x i).val) :
    encodeCell a (Memo.prev x i) + stride a i = encodeCell a x := by
  unfold encodeCell
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, (Memo.prev x i j).val * stride a j =
      ∑ j ∈ Finset.univ.erase i, (x j).val * stride a j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Memo.prev, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hhead : (Memo.prev x i i).val * stride a i + stride a i = (x i).val * stride a i := by
    simp only [Memo.prev, Function.update_self]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    rw [ht, Nat.succ_sub_one, Nat.succ_mul]
  omega

theorem decodeCell_sub_stride (a : Point (Fin s)) {k : Nat} (hk : k < gridSize s a)
    (i : Fin s) (hi : 0 < (decodeCell a k i).val) :
    k - stride a i < k ∧ decodeCell a (k - stride a i) = Memo.prev (decodeCell a k) i := by
  have hprev := encodeCell_prev a (decodeCell a k) i hi
  rw [encodeCell_decodeCell a hk] at hprev
  have hpos : 0 < stride a i := stride_pos a i
  refine ⟨by omega, ?_⟩
  rw [show k - stride a i = encodeCell a (Memo.prev (decodeCell a k) i) by omega,
    decodeCell_encodeCell]

/-- Bundled mixed-radix addressing and topological-order properties: `encodeCell`
and `decodeCell` invert each other on `0, ..., gridSize s a - 1`, map `0` to the
origin and `gridSize s a - 1` to `Memo.last a`, and map every predecessor
`Memo.prev x i` strictly backwards by `stride a i`. -/
theorem mixedRadix_roundtrip (a : Point (Fin s)) :
    0 < gridSize s a ∧
    (∀ c : Memo.Cell a, encodeCell a c < gridSize s a ∧ decodeCell a (encodeCell a c) = c) ∧
    (∀ k : Nat, k < gridSize s a → encodeCell a (decodeCell a k) = k) ∧
    decodeCell a 0 = (fun _ => 0) ∧
    decodeCell a (gridSize s a - 1) = Memo.last a ∧
    (∀ (x : Memo.Cell a) (i : Fin s), 0 < (x i).val →
      encodeCell a (Memo.prev x i) + stride a i = encodeCell a x ∧
      encodeCell a (Memo.prev x i) < encodeCell a x) := by
  refine ⟨gridSize_pos a, fun c => ⟨encodeCell_lt a c, decodeCell_encodeCell a c⟩,
    fun k hk => encodeCell_decodeCell a hk, decodeCell_zero a, decodeCell_last a,
    fun x i hi => ⟨encodeCell_prev a x i hi, ?_⟩⟩
  have := encodeCell_prev a x i hi
  have := stride_pos a i
  omega

end MixedRadix

/-! ### Sequential DP builder correctness, size bounds, and operation counts -/

section TableCorrectness

variable {s : Nat}

private theorem prev_point_eq {a : Point (Fin s)} (x : Memo.Cell a) (i : Fin s) :
    Memo.point (Memo.prev x i) = lower (Memo.point x) i := by
  funext j
  by_cases h : j = i
  · subst h; simp [Memo.point, Memo.prev, lower]
  · simp [Memo.point, Memo.prev, lower, h]

@[simp] theorem buildTable_length (g : Transcript s → Bool) (a : Point (Fin s)) :
    ∀ m : Nat, (buildTable g a m).length = m
  | 0 => rfl
  | m + 1 => by simp [buildTable, buildTable_length g a m]

theorem buildTable_getElem (g : Transcript s → Bool) (a : Point (Fin s)) :
    ∀ m : Nat, m ≤ gridSize s a → ∀ (j : Nat) (hj : j < m),
      (buildTable g a m)[j]'(by rw [buildTable_length]; exact hj) =
        gridValue g (Memo.point (decodeCell a j))
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, j, hj => by
    simp only [buildTable]
    by_cases hlt : j < m
    · rw [List.getElem_append_left (by rw [buildTable_length]; exact hlt)]
      exact buildTable_getElem g a m (by omega) j hlt
    · have hjm : j = m := by omega
      subst hjm
      rw [List.getElem_append_right (by rw [buildTable_length])]
      have hidx : j - (buildTable g a j).length = 0 := by rw [buildTable_length]; omega
      simp only [hidx, List.getElem_cons_zero]
      unfold cellValue
      conv_rhs => rw [gridValue]
      dsimp only
      refine Finset.sup_congr rfl fun i _ => ?_
      by_cases hpos : 0 < (decodeCell a j i).val
      · have hpos' : 0 < Memo.point (decodeCell a j) i := hpos
        obtain ⟨hsub_lt, hsub_eq⟩ := decodeCell_sub_stride a hm i hpos
        have hlen : j - stride a i < (buildTable g a j).length := by
          rw [buildTable_length]; exact hsub_lt
        rw [ite_eq_left hpos, dite_eq_left hpos', List.getElem?_eq_getElem hlen, Option.getD_some,
          buildTable_getElem g a j (by omega) (j - stride a i) hsub_lt,
          hsub_eq, prev_point_eq]
      · have hpos' : ¬ 0 < Memo.point (decodeCell a j) i := hpos
        rw [ite_eq_right hpos, dite_eq_right hpos']

theorem buildTable_eq_map (g : Transcript s → Bool) (a : Point (Fin s))
    {m : Nat} (hm : m ≤ gridSize s a) :
    buildTable g a m = (List.range m).map fun k => gridValue g (Memo.point (decodeCell a k)) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [buildTable_length] at hj
  rw [buildTable_getElem g a m hm j hj, List.getElem_map, List.getElem_range]

theorem solveValue_eq_gridValue (g : Transcript s → Bool) (a : Point (Fin s)) :
    solveValue g a = gridValue g a := by
  have hpos : 0 < gridSize s a := gridSize_pos a
  have hlt : gridSize s a - 1 < gridSize s a := by omega
  have hlen : gridSize s a - 1 < (solveTable g a).length := by
    rw [solveTable, buildTable_length]; exact hlt
  rw [solveValue, List.getElem?_eq_getElem hlen, Option.getD_some]
  change (buildTable g a (gridSize s a))[gridSize s a - 1]'(by rw [buildTable_length]; exact hlt) = _
  rw [buildTable_getElem g a (gridSize s a) le_rfl (gridSize s a - 1) hlt, decodeCell_last]
  rfl

theorem solveValue_eq_memo (g : Transcript s → Bool) (a : Point (Fin s)) :
    solveValue g a = (Memo.solve g a).table (Memo.last a) := by
  rw [solveValue_eq_gridValue, Memo.table]
  rfl

private theorem changePath_advance_le (g : Transcript s → Bool)
    {c d : Point (Fin s)} {k : Nat} (h : ChangePath Advance (parity g) c d k) :
    (∑ i, c i) + k ≤ ∑ i, d i := by
  induction h with
  | nil => simp
  | @snoc y z l _ hstep ih =>
    obtain ⟨i, rfl⟩ := hstep
    have hsum : ∑ j : Fin s, Function.update y i (y i + 1) j = (∑ j : Fin s, y j) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest :
          ∑ j ∈ Finset.univ.erase i, Function.update y i (y i + 1) j =
          ∑ j ∈ Finset.univ.erase i, y j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
      rw [Function.update_self, hrest]
      omega
    have hbit := bitChange_le_one (parity g y) (parity g (Function.update y i (y i + 1)))
    omega

theorem gridValue_le_totalBudget (g : Transcript s → Bool) (a : Point (Fin s))
    (c : Memo.Cell a) : gridValue g (Memo.point c) ≤ totalBudget a := by
  have h := changePath_advance_le g (grid_attained g (Memo.point c))
  simp only [Finset.sum_const_zero, Nat.zero_add] at h
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  exact Nat.lt_succ_iff.mp (c i).isLt

theorem totalBudget_succ_le_gridSize :
    ∀ {s : Nat} (a : Point (Fin s)), totalBudget a + 1 ≤ gridSize s a
  | 0, _ => by simp [totalBudget, gridSize]
  | n + 1, a => by
    rw [totalBudget, gridSize, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have ih := totalBudget_succ_le_gridSize (fun i : Fin n => a i.castSucc)
    dsimp only [totalBudget, gridSize] at ih
    calc (∑ i : Fin n, a i.castSucc) + a (Fin.last n) + 1
        ≤ (∑ i : Fin n, a i.castSucc + 1) * (a (Fin.last n) + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      _ ≤ (∏ i : Fin n, (a i.castSucc + 1)) * (a (Fin.last n) + 1) :=
          Nat.mul_le_mul_right _ ih

theorem encodeTable_eq_table (xs : List Nat) :
    encodeTable xs = BitEmit.table (xs.map fun v => List.replicate v true) := by
  simp [encodeTable, BitEmit.table, List.flatMap_map]

theorem encodeTable_length (xs : List Nat) :
    (encodeTable xs).length = (xs.map fun v => 2 * v + 1).sum := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [encodeTable, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      frame, unary_length, List.length_replicate, List.length_nil] at ih ⊢
    omega

private theorem encodeTable_length_le :
    ∀ {xs : List Nat} {B : Nat}, (∀ v ∈ xs, v ≤ B) →
      (encodeTable xs).length ≤ xs.length * (2 * B + 1)
  | [], _, _ => by simp [encodeTable]
  | v :: xs, B, hB => by
    have hv : v ≤ B := hB v List.mem_cons_self
    have ih := encodeTable_length_le (xs := xs) (B := B)
      fun u hu => hB u (List.mem_cons_of_mem _ hu)
    rw [encodeTable_length] at ih ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul xs.length,
      Nat.add_comm (2 * v + 1)]
    exact Nat.add_le_add ih (by omega)

theorem encodeTable_buildTable_length_le (g : Transcript s → Bool) (a : Point (Fin s))
    {m : Nat} (hm : m ≤ gridSize s a) :
    (encodeTable (buildTable g a m)).length ≤ gridSize s a * (2 * totalBudget a + 1) := by
  have hmem : ∀ v ∈ buildTable g a m, v ≤ totalBudget a := by
    intro v hv
    rw [buildTable_eq_map g a hm] at hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    exact gridValue_le_totalBudget g a (decodeCell a k)
  refine (encodeTable_length_le hmem).trans ?_
  rw [buildTable_length]
  exact Nat.mul_le_mul_right _ hm

theorem encodeTable_injective : Function.Injective encodeTable := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons v ys =>
      have hl := congrArg List.length h
      simp [encodeTable, frame] at hl
      omega
  | cons v xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have hl := congrArg List.length h
      simp [encodeTable, frame] at hl
    | cons w ys =>
      simp only [encodeTable, List.flatMap_cons, frame, List.append_nil, List.append_assoc] at h
      have hu := congrArg readUnary h
      rw [readUnary_encode, readUnary_encode] at hu
      simp only [Option.some.injEq, Prod.mk.injEq, List.length_replicate] at hu
      obtain ⟨rfl, htail⟩ := hu
      have hrest := List.append_cancel_left htail
      exact congrArg (List.cons v) (ih (by simpa [encodeTable, frame] using hrest))

private theorem trace_spec (g : Transcript s → Bool) (a : Point (Fin s)) :
    ∀ m : Nat,
      let st := trace g a m
      st.table = buildTable g a m ∧
      st.writes = m ∧
      st.decodes = m ∧
      st.coordChecks = m * s ∧
      st.reads = ∑ k : Fin m, (Memo.inputs (decodeCell a k.val)).card ∧
      st.evals = st.reads + m
  | 0 => by simp [trace, buildTable]
  | m + 1 => by
    obtain ⟨ht, hw, hd, hc, hr, he⟩ := trace_spec g a m
    simp only [trace, traceStep, buildTable, ht, hw, hd, hc, hr, he,
      Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    refine ⟨trivial, trivial, trivial, by rw [Nat.succ_mul], trivial, by omega⟩

/-- Full correctness and explicit operation/space accounting for the sequential
mixed-radix DP `execute g a`: table size, writes, index decodings, coordinate
checks, predecessor reads, outer-function evaluations, and encoded table bit-length. -/
theorem execute_correct_and_cost (g : Transcript s → Bool) (a : Point (Fin s)) :
    let st := execute g a
    st.table = solveTable g a ∧
    (∀ (k : Nat), k < gridSize s a →
      st.table[k]? = some (gridValue g (Memo.point (decodeCell a k)))) ∧
    solveValue g a = (Memo.solve g a).table (Memo.last a) ∧
    st.table.length = gridSize s a ∧
    st.writes = gridSize s a ∧
    st.decodes = gridSize s a ∧
    st.coordChecks = gridSize s a * s ∧
    st.reads = ∑ x : Memo.Cell a, (Memo.inputs x).card ∧
    st.reads = (Memo.solve g a).reads ∧
    st.reads ≤ gridSize s a * s ∧
    st.evals = st.reads + gridSize s a ∧
    st.evals ≤ gridSize s a * (s + 1) ∧
    (encodeTable st.table).length ≤ gridSize s a * (2 * totalBudget a + 1) ∧
    (encodeTable st.table).length ≤ gridSize s a * (2 * gridSize s a) := by
  obtain ⟨ht, hw, hd, hc, hr, he⟩ := trace_spec g a (gridSize s a)
  have hreads :
      (∑ k : Fin (gridSize s a), (Memo.inputs (decodeCell a k.val)).card) =
        ∑ x : Memo.Cell a, (Memo.inputs x).card := by
    refine (Fintype.sum_equiv (cellEquiv a) _ _ fun x => ?_).symm
    simp [cellEquiv, decodeCell_encodeCell]
  have hcost := Memo.cost g a
  have hreads_le : (∑ x : Memo.Cell a, (Memo.inputs x).card) ≤ gridSize s a * s := by
    simpa [gridSize, hcost.2.2.1] using hcost.2.2.2
  rw [← hcost.2.2.1] at hreads
  have hlen : (encodeTable (solveTable g a)).length ≤ gridSize s a * (2 * totalBudget a + 1) :=
    encodeTable_buildTable_length_le g a le_rfl
  have hbud : totalBudget a + 1 ≤ gridSize s a := totalBudget_succ_le_gridSize a
  have hlen_sq : (encodeTable (solveTable g a)).length ≤ gridSize s a * (2 * gridSize s a) :=
    hlen.trans (Nat.mul_le_mul_left _ (by omega))
  dsimp only [execute] at *
  refine ⟨ht, fun k hk => ?_, solveValue_eq_memo g a,
    by rw [ht]; exact buildTable_length g a (gridSize s a), hw, hd, hc,
    hr.trans (hreads.trans hcost.2.2.1), hr.trans hreads,
    by rw [hr, hreads, hcost.2.2.1]; exact hreads_le,
    he, ?_, by rw [ht]; exact hlen, by rw [ht]; exact hlen_sq⟩
  · have hkl : k < (buildTable g a (gridSize s a)).length := by rw [buildTable_length]; exact hk
    rw [ht, List.getElem?_eq_getElem hkl, buildTable_getElem g a (gridSize s a) le_rfl k hk]
  · rw [he, hr, hreads, hcost.2.2.1]
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right hreads_le _

end TableCorrectness

/-! ### `BitEmit` combinators for polynomial-time execution -/

section BitEmitHelpers

private theorem poly_eval_mono (P : Polynomial Nat) {a b : Nat} (h : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

/-- Unpack `Counts` into an explicit `SATQueryCertificate.Generator` and `FinTM2`
time bound `P.eval (cost x)` whenever the input length is polynomially bounded by `cost x`. -/
theorem counts_to_timed {X : Type} {input : X → List Bool} {f cost : X → Nat}
    (hf : Counts input f) (Q : Polynomial Nat)
    (hle : ∀ x, (input x).length ≤ Q.eval (cost x)) :
    TimedCount input f cost := by
  obtain ⟨G, hG⟩ := hf
  refine ⟨G, G.clock.comp Q, fun x => ⟨hG x, ?_⟩⟩
  obtain ⟨r⟩ := G.runs (input x)
  rw [hG x] at r
  refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩⟩
  rw [Polynomial.eval_comp]
  exact poly_eval_mono G.clock (hle x)

private theorem counts_max {X : Type} {inp : X → List Bool} {f g : X → Nat}
    (hf : Counts inp f) (hg : Counts inp g) : Counts inp (fun x => max (f x) (g x)) :=
  (Writes.branch (hf.le hg) hg hf).eq fun x => by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, Nat.le_of_not_ge h]

private def supPrefix {n : Nat} (f : Fin n → Nat) (m : Nat) : Nat :=
  Finset.univ.sup fun i : Fin n => if i.val < m then f i else 0

private theorem supPrefix_zero {n : Nat} (f : Fin n → Nat) : supPrefix f 0 = 0 := by
  simp [supPrefix]

private theorem supPrefix_succ {n : Nat} (f : Fin n → Nat) {m : Nat} (hm : m < n) :
    supPrefix f (m + 1) = max (supPrefix f m) (f ⟨m, hm⟩) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases h1 : i.val < m
    · have h2 : i.val < m + 1 := by omega
      rw [ite_eq_left h2]
      refine le_trans ?_ (le_max_left _ _)
      exact (ite_eq_left h1).symm.trans_le (Finset.le_sup (f := fun j : Fin n =>
        if j.val < m then f j else 0) (Finset.mem_univ i))
    · by_cases h2 : i.val < m + 1
      · have hi : i = ⟨m, hm⟩ := Fin.ext (show i.val = m by omega)
        subst hi
        simp
      · simp [h2]
  · refine max_le ?_ ?_
    · refine Finset.sup_le fun i _ => ?_
      by_cases h1 : i.val < m
      · rw [ite_eq_left h1]
        have h2 : i.val < m + 1 := by omega
        exact (ite_eq_left h2).symm.trans_le (Finset.le_sup (f := fun j : Fin n =>
          if j.val < m + 1 then f j else 0) (Finset.mem_univ i))
      · simp [h1]
    · have hm' : (⟨m, hm⟩ : Fin n).val < m + 1 := Nat.lt_succ_self m
      exact (ite_eq_left hm').symm.trans_le (Finset.le_sup (f := fun j : Fin n =>
        if j.val < m + 1 then f j else 0) (Finset.mem_univ (⟨m, hm⟩ : Fin n)))

private theorem supPrefix_full {n : Nat} (f : Fin n → Nat) :
    supPrefix f n = Finset.univ.sup f :=
  Finset.sup_congr rfl fun i _ => ite_eq_left i.isLt

private theorem supPrefix_le_sum {n : Nat} (f : Fin n → Nat) (m : Nat) :
    supPrefix f m ≤ ∑ i : Fin n, f i := by
  refine Finset.sup_le fun i _ => ?_
  by_cases h : i.val < m
  · rw [ite_eq_left h]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · simp [h]

private theorem counts_sup {X : Type} {inp : X → List Bool} {n : X → Nat}
    (hn : Counts inp n) (f : ∀ x, Fin (n x) → Nat)
    (hf : Counts (rowInput inp n) (fun z => f z.1 z.2)) :
    Counts inp (fun x => Finset.univ.sup (f x)) := by
  let v := fun x m => List.replicate (supPrefix (f x) m) true
  have hsum : Counts inp (fun x => ∑ i : Fin (n x), f x i) := Counts.sum hn f hf
  have hstart : Writes inp (fun x => v x 0) :=
    (Counts.constant inp 0).same fun x => (supPrefix_zero (f x)).symm
  have hstep : ∀ (u : Rows n → List Bool), Writes u (fun z => inp z.1) →
      Counts u (fun z => z.2.val) → Writes u (fun z => v z.1 z.2.val) →
      Writes u (fun z => v z.1 (z.2.val + 1)) := by
    intro u src idx old
    have hfi : Counts u (fun z => f z.1 z.2) :=
      hf.pull id (idx.unary.append src)
    exact (counts_max old hfi).same fun z => (supPrefix_succ (f z.1) z.2.isLt).symm
  have hbound : ∀ x m, m ≤ n x → (v x m).length ≤ ∑ i : Fin (n x), f x i := by
    intro x m _
    simpa [v] using supPrefix_le_sum (f x) m
  exact Counts.same (Writes.boundedSteps hn hsum v hstart hstep hbound) fun x => supPrefix_full (f x)

private theorem counts_lookupTable {X : Type} {inp : X → List Bool}
    {tbl : X → List Nat} {idx : X → Nat}
    (ht : Writes inp (fun x => encodeTable (tbl x)))
    (hlen : Counts inp (fun x => (tbl x).length))
    (hidx : Counts inp idx) :
    Counts inp (fun x => (tbl x)[idx x]?.getD 0) := by
  let rows := fun x => (tbl x).map fun v => List.replicate v true
  have ht' : Writes inp (fun x => BitEmit.table (rows x)) :=
    ht.eq fun x => encodeTable_eq_table (tbl x)
  have hl' : Counts inp (fun x => (rows x).length) :=
    hlen.same fun x => (List.length_map _).symm
  refine (Writes.wordAt ht' hl' hidx).eq fun x => ?_
  simp only [rows, List.getElem?_map]
  cases (tbl x)[idx x]? <;> rfl

private theorem writes_stride {X Y : Type} {inp : X → List Bool} {I : X → Instance}
    (h : Uniform inp I) {t : Y → List Bool} (u : Y → X)
    (hu : Writes t (fun y => inp (u y)))
    (j : ∀ y, Fin (I (u y)).components)
    (hj : Counts t (fun y => (j y).val)) :
    Counts t (fun y => stride (I (u y)).bound (j y)) := by
  let v := fun y m => List.replicate (partialSize (I (u y)).bound m) true
  have hsize : Counts t (fun y => gridSize (I (u y)).components (I (u y)).bound) :=
    h.size.pull u hu
  have hstart : Writes t (fun y => v y 0) :=
    (Counts.constant t 1).same fun y => (partialSize_zero (I (u y)).bound).symm
  have hstep : ∀ (w : Rows (fun y => (j y).val) → List Bool),
      Writes w (fun z => t z.1) → Counts w (fun z => z.2.val) →
      Writes w (fun z => v z.1 z.2.val) → Writes w (fun z => v z.1 (z.2.val + 1)) := by
    intro w src m old
    have hm_lt : ∀ z : Rows (fun y => (j y).val), z.2.val < (I (u z.1)).components :=
      fun z => Nat.lt_trans z.2.isLt (j z.1).isLt
    have hrow : Writes w (fun z => rowInput inp (fun x => (I x).components)
        ⟨u z.1, ⟨z.2.val, hm_lt z⟩⟩) :=
      m.unary.append (hu.pull Sigma.fst src)
    have hbd : Counts w (fun z => (I (u z.1)).bound ⟨z.2.val, hm_lt z⟩) :=
      h.bound.pull (fun z => ⟨u z.1, ⟨z.2.val, hm_lt z⟩⟩) hrow
    exact (Counts.mul old (hbd.add (Counts.constant w 1))).same fun z =>
      (partialSize_succ (I (u z.1)).bound (hm_lt z)).symm
  have hbound : ∀ y m, m ≤ (j y).val →
      (v y m).length ≤ gridSize (I (u y)).components (I (u y)).bound := by
    intro y m _
    simpa [v] using partialSize_le_gridSize (I (u y)).bound m
  exact Writes.boundedSteps hj hsize v hstart hstep hbound

private theorem counts_decodeCoord {X Y : Type} {inp : X → List Bool} {I : X → Instance}
    (h : Uniform inp I) {t : Y → List Bool} (u : Y → X)
    (hu : Writes t (fun y => inp (u y)))
    (k : Y → Nat) (hk : Counts t k)
    (j : ∀ y, Fin (I (u y)).components)
    (hj : Counts t (fun y => (j y).val)) :
    Counts t (fun y => (decodeCell (I (u y)).bound (k y) (j y)).val) := by
  have hst := writes_stride h u hu j hj
  have hbd : Counts t (fun y => (I (u y)).bound (j y)) :=
    h.bound.pull (fun y => ⟨u y, j y⟩) (hj.unary.append hu)
  exact (hk.div hst).mod (hbd.add (Counts.constant t 1))

private theorem tests_cellParity {X Y : Type} {inp : X → List Bool} {I : X → Instance}
    (h : Uniform inp I) {t : Y → List Bool} (u : Y → X)
    (hu : Writes t (fun y => inp (u y)))
    (k : Y → Nat) (hk : Counts t k) :
    Tests t (fun y => parity (I (u y)).output (Memo.point (decodeCell (I (u y)).bound (k y)))) := by
  let s_t := fun y => (I (u y)).components
  have hs_t : Counts t s_t := h.components.pull u hu
  let bits : ∀ y, Transcript (s_t y) :=
    fun y j => (decodeCell (I (u y)).bound (k y) j).val % 2 == 1
  have hbits : Writes t (fun y => List.ofFn (bits y)) := by
    apply Writes.digits hs_t bits
    have hcoord := counts_decodeCoord h (fun z : Rows s_t => u z.1) (hu.row s_t)
      (fun z => k z.1) (hk.row s_t) (fun z => z.2) (Counts.column t s_t)
    exact ((hcoord.mod (Counts.constant _ 2)).equal (Counts.constant _ 1)).same fun z =>
      Bool.eq_iff_iff.mpr (by simp [bits])
  exact h.output u bits hu hbits

/-- Construct the uniform table builder in `BitEmit`: builds `encodeTable (solveTable ...)`
by iterating `Writes.boundedSteps` over `k = 0, ..., gridSize - 1`, decoding coordinates,
computing mixed-radix strides and predecessor addresses, reading the framed table, and
evaluating the outer Boolean function. -/
theorem uniform_table {X : Type} {input : X → List Bool} {I : X → Instance}
    (h : Uniform input I) :
    Writes input (fun x => encodeTable (solveTable (I x).output (I x).bound)) := by
  let N := fun x => gridSize (I x).components (I x).bound
  let cap := fun x => N x * (2 * N x)
  let v := fun x m => encodeTable (buildTable (I x).output (I x).bound m)
  have hN : Counts input N := h.size
  have hcap : Counts input cap := hN.mul ((Counts.constant input 2).mul hN)
  have hstart : Writes input (fun x => v x 0) := Writes.fixed input []
  have hstep : ∀ (u : Rows N → List Bool), Writes u (fun z => input z.1) →
      Counts u (fun z => z.2.val) → Writes u (fun z => v z.1 z.2.val) →
      Writes u (fun z => v z.1 (z.2.val + 1)) := by
    intro u src hk hold
    let s_u := fun z : Rows N => (I z.1).components
    have hs_u : Counts u s_u := h.components.pull Sigma.fst src
    have hpx := tests_cellParity h Sigma.fst src (fun z => z.2.val) hk
    let term : ∀ z : Rows N, Fin (s_u z) → Nat := fun z i =>
      let c := decodeCell (I z.1).bound z.2.val
      let tbl := buildTable (I z.1).output (I z.1).bound z.2.val
      let px := parity (I z.1).output (Memo.point c)
      if 0 < (c i).val then
        tbl[z.2.val - stride (I z.1).bound i]?.getD 0 +
          bitChange (parity (I z.1).output (Memo.point (Memo.prev c i))) px
      else 0
    have hterm : Counts (rowInput u s_u) (fun w => term w.1 w.2) := by
      let uX : Rows s_u → X := fun w => w.1.1
      have huX : Writes (rowInput u s_u) (fun w => input (uX w)) := src.row s_u
      have hk' : Counts (rowInput u s_u) (fun w => w.1.2.val) := hk.row s_u
      have hi' : Counts (rowInput u s_u) (fun w => w.2.val) := Counts.column u s_u
      have hci := counts_decodeCoord h uX huX (fun w => w.1.2.val) hk' (fun w => w.2) hi'
      have hpos : Tests (rowInput u s_u)
          (fun w => decide (0 < (decodeCell (I w.1.1).bound w.1.2.val w.2).val)) :=
        (Counts.constant _ 0).lt hci
      have hst := writes_stride h uX huX (fun w => w.2) hi'
      have haddr : Counts (rowInput u s_u) (fun w => w.1.2.val - stride (I w.1.1).bound w.2) :=
        hk'.sub hst
      have hlen' : Counts (rowInput u s_u)
          (fun w => (buildTable (I w.1.1).output (I w.1.1).bound w.1.2.val).length) :=
        hk'.same fun w => (buildTable_length _ _ _).symm
      have hprevVal : Counts (rowInput u s_u)
          (fun w => (buildTable (I w.1.1).output (I w.1.1).bound w.1.2.val)[
            w.1.2.val - stride (I w.1.1).bound w.2]?.getD 0) :=
        counts_lookupTable (hold.row s_u) hlen' haddr
      have hpprev := tests_cellParity h uX huX
        (fun w => w.1.2.val - stride (I w.1.1).bound w.2) haddr
      have hpx' : Tests (rowInput u s_u)
          (fun w => parity (I w.1.1).output (Memo.point (decodeCell (I w.1.1).bound w.1.2.val))) :=
        Writes.row hpx s_u
      have hflip : Counts (rowInput u s_u) (fun w =>
          if !(parity (I w.1.1).output (Memo.point
              (decodeCell (I w.1.1).bound (w.1.2.val - stride (I w.1.1).bound w.2))) ==
            parity (I w.1.1).output (Memo.point (decodeCell (I w.1.1).bound w.1.2.val)))
          then 1 else 0) :=
        (hpprev.beq hpx').not.weight (Counts.constant _ 1)
      refine (hpos.weight (hprevVal.add hflip)).same fun w => ?_
      dsimp only [term]
      by_cases hp : 0 < (decodeCell (I w.1.1).bound w.1.2.val w.2).val
      · have hsub := (decodeCell_sub_stride (I w.1.1).bound w.1.2.isLt w.2 hp).2
        simp only [hp, ite_true, hsub, bitChange]
        cases parity (I w.1.1).output (Memo.point
            (Memo.prev (decodeCell (I w.1.1).bound w.1.2.val) w.2)) <;>
          cases parity (I w.1.1).output (Memo.point (decodeCell (I w.1.1).bound w.1.2.val)) <;>
          rfl
      · simp [hp]
    have hval : Counts u (fun z => cellValue (I z.1).output (I z.1).bound
        (buildTable (I z.1).output (I z.1).bound z.2.val) z.2.val) :=
      counts_sup hs_u term hterm
    refine (hold.append (hval.pair (Writes.fixed u []))).eq fun z => ?_
    simp [v, buildTable, encodeTable]
  have hbound : ∀ x m, m ≤ N x → (v x m).length ≤ cap x := by
    intro x m hm
    have h1 := encodeTable_buildTable_length_le (I x).output (I x).bound hm
    have h2 := totalBudget_succ_le_gridSize (I x).bound
    exact h1.trans (Nat.mul_le_mul_left _ (by dsimp only [N]; omega))
  exact Writes.boundedSteps hN hcap v hstart hstep hbound

end BitEmitHelpers

/-! ### Main total-runtime theorems -/

/-- Total polynomial-time computation of the full mixed-radix DP table and final
component-grid value for any uniform family of grid instances with polynomially
writable grid size (including traversal-order generation, stride addressing,
table lookup, and outer Boolean function evaluation). -/
theorem uniform_runtime {X : Type} {input : X → List Bool} {I : X → Instance}
    (h : Uniform input I) :
    Writes input (fun x => encodeTable (solveTable (I x).output (I x).bound)) ∧
    Counts input (fun x => gridValue (I x).output (I x).bound) ∧
    Counts input (fun x => (Memo.solve (I x).output (I x).bound).table (Memo.last (I x).bound)) ∧
    TimedCount input
      (fun x => (Memo.solve (I x).output (I x).bound).table (Memo.last (I x).bound))
      (fun x => (input x).length) := by
  have htbl := uniform_table h
  have hlen : Counts input (fun x => (solveTable (I x).output (I x).bound).length) :=
    h.size.same fun x => (buildTable_length _ _ _).symm
  have hlast : Counts input (fun x => gridSize (I x).components (I x).bound - 1) :=
    h.size.sub (Counts.constant input 1)
  have hsolve : Counts input (fun x => solveValue (I x).output (I x).bound) :=
    counts_lookupTable htbl hlen hlast
  have hgv : Counts input (fun x => gridValue (I x).output (I x).bound) :=
    hsolve.same fun x => solveValue_eq_gridValue _ _
  have hmemo : Counts input
      (fun x => (Memo.solve (I x).output (I x).bound).table (Memo.last (I x).bound)) :=
    hsolve.same fun x => solveValue_eq_memo _ _
  have htimed := counts_to_timed (cost := fun x => (input x).length) hmemo Polynomial.X
    (fun x => by simp)
  exact ⟨htbl, hgv, hmemo, htimed⟩

/-- Unpacked variable-`s` version of `uniform_runtime`. -/
theorem variable_runtime {X : Type} {inp : X → List Bool}
    (s : X → Nat) (a : ∀ x, Point (Fin (s x)))
    (g : ∀ x, Transcript (s x) → Bool)
    (hs : Counts inp s)
    (ha : Counts (rowInput inp s) (fun z => a z.1 z.2))
    (hsize : Counts inp (fun x => gridSize (s x) (a x)))
    (hg : OutputEvaluator inp s g) :
    Writes inp (fun x => encodeTable (buildTable (g x) (a x) (gridSize (s x) (a x)))) ∧
    Counts inp (fun x => gridValue (g x) (a x)) ∧
    Counts inp (fun x => (Memo.solve (g x) (a x)).table (Memo.last (a x))) ∧
    TimedCount inp (fun x => (Memo.solve (g x) (a x)).table (Memo.last (a x)))
      (fun x => (inp x).length) :=
  uniform_runtime (I := fun x => ⟨s x, a x, g x⟩) ⟨⟨hs, ha, hg⟩, hsize⟩

/-- When the raw input is framed with `gridSize` unary tokens (`paddedInput`), a
single `FinTM2` evaluates the entire DP table and final value in time polynomial
in `|input x| + ∏ i, (bound i + 1)`, even when the component count `s` grows. -/
theorem padded_runtime {X : Type} {input : X → List Bool} {I : X → Instance}
    (h : UniformRaw input I) :
    Writes (paddedInput input I)
      (fun x => encodeTable (solveTable (I x).output (I x).bound)) ∧
    Counts (paddedInput input I)
      (fun x => (Memo.solve (I x).output (I x).bound).table (Memo.last (I x).bound)) ∧
    TimedCount (paddedInput input I)
      (fun x => (Memo.solve (I x).output (I x).bound).table (Memo.last (I x).bound))
      (fun x => (input x).length + gridSize (I x).components (I x).bound) := by
  obtain ⟨hsrc, hpad⟩ := read_frame (s := paddedInput input I) (w := input)
    (r := fun x => List.replicate (gridSize (I x).components (I x).bound) true)
    (Writes.input (paddedInput input I))
  have hunif : Uniform (paddedInput input I) I :=
    { components := h.components.pull id hsrc
      bound := h.bound.pull id ((Counts.column _ _).unary.append (hsrc.row _))
      output := fun u v hu hv => h.output u v (hsrc.pull u hu) hv
      size := hpad }
  obtain ⟨htbl, _, hmemo, _⟩ := uniform_runtime hunif
  let Q : Polynomial Nat := Polynomial.C 2 * Polynomial.X + Polynomial.C 1
  have hle : ∀ x, (paddedInput input I x).length ≤
      Q.eval ((input x).length + gridSize (I x).components (I x).bound) := by
    intro x
    simp only [paddedInput, frame, Q, List.length_append, unary_length, List.length_replicate,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨htbl, hmemo, counts_to_timed hmemo Q hle⟩

private theorem fixed_bounds {X : Type} {inp : X → List Bool} :
    ∀ (s : Nat) (a : X → Point (Fin s)),
      (∀ i : Fin s, Counts inp (fun x => a x i)) →
      Counts (rowInput inp (fun _ => s)) (fun z => a z.1 z.2) ∧
        Counts inp (fun x => gridSize s (a x))
  | 0, _, _ =>
    ⟨(Writes.fixed _ []).eq fun z => Fin.elim0 z.2,
     (Counts.constant inp 1).same fun _ => by simp [gridSize]⟩
  | s + 1, a, ha => by
    obtain ⟨hrow, hsz⟩ := fixed_bounds s (fun x i => a x i.succ) (fun i => ha i.succ)
    have hrow' : Counts (rowInput inp (fun _ => s + 1)) (fun z => a z.1 z.2) := by
      have col := Counts.column inp (fun _ => s + 1)
      have src : Writes (rowInput inp (fun _ => s + 1)) (fun z => inp z.1) :=
        (Writes.input inp).row (fun _ => s + 1)
      refine Writes.decideCases (col.equal (Counts.constant _ 0)) ?_ ?_
      · refine ((ha 0).pull (fun w => w.val.1) (src.reindex Subtype.val)).same fun w => ?_
        exact congrArg (a w.val.1) (Fin.ext w.property).symm
      · let prev : {z : Rows (fun _ : X => s + 1) // z.2.val ≠ 0} → Rows (fun _ : X => s) :=
          fun w => ⟨w.val.1, ⟨w.val.2.val - 1, by
            dsimp only
            have h1 : w.val.2.val < s + 1 := w.val.2.isLt
            have h2 : w.val.2.val ≠ 0 := w.property
            omega⟩⟩
        have hidx : Counts (fun w : {z : Rows (fun _ : X => s + 1) // z.2.val ≠ 0} =>
            rowInput inp (fun _ => s + 1) w.val) (fun w => (prev w).2.val) :=
          Counts.sub (col.reindex Subtype.val) (Counts.constant _ 1)
        have hprevIn := hidx.unary.append (src.reindex Subtype.val)
        refine (hrow.pull prev hprevIn).same fun w => ?_
        have hw : (prev w).2.succ = w.val.2 := by
          apply Fin.ext
          have h2 : w.val.2.val ≠ 0 := w.property
          simp only [prev, Fin.val_succ]
          omega
        rw [hw]
    have hsz' : Counts inp (fun x => gridSize (s + 1) (a x)) :=
      (((ha 0).add (Counts.constant inp 1)).mul hsz).same fun x => by
        symm; rw [gridSize, Fin.prod_univ_succ]; rfl
    exact ⟨hrow', hsz'⟩

/-- For any fixed component count `s`, polynomially computable component bounds
and a uniform outer-function evaluator assemble directly into a `Uniform` instance
(since `∏ i : Fin s, (a x i + 1)` is a fixed-degree polynomial in the bounds). -/
theorem fixed_uniform {X : Type} {input : X → List Bool}
    (s : Nat) (a : X → Point (Fin s)) (g : X → Transcript s → Bool)
    (ha : ∀ i : Fin s, Counts input (fun x => a x i))
    (hg : OutputEvaluator input (fun _ => s) g) :
    Uniform input (fun x => ⟨s, a x, g x⟩) := by
  obtain ⟨hrow, hsz⟩ := fixed_bounds s a ha
  exact ⟨⟨Counts.constant input s, hrow, hg⟩, hsz⟩

/-- For fixed `s`, pointwise computable truth-table entries yield a uniform
`OutputEvaluator` via a constant-depth decision tree over the `s` input bits. -/
theorem output_of_fixed_table {X : Type} {input : X → List Bool} :
    ∀ (s : Nat) (g : X → Transcript s → Bool),
      (∀ v : Transcript s, Tests input (fun x => g x v)) →
      OutputEvaluator input (fun _ => s) g
  | 0, g, hg, _, _, u, v, hu, _ =>
    Tests.same (Writes.pull (hg Fin.elim0) u hu) fun y =>
      congrArg (g (u y)) (funext fun i => Fin.elim0 i)
  | s + 1, g, hg, Y, t, u, v, hu, hv => by
    let tail : Y → Transcript s := fun y i => v y i.succ
    have htail : Writes t (fun y => List.ofFn (tail y)) := by
      refine (hv.drop (Counts.constant t 1)).eq fun y => ?_
      rw [List.ofFn_succ, List.drop_succ_cons, List.drop_zero]
    have hbit : Tests t (fun y => v y 0) :=
      Tests.digit hv (fun _ => (0 : Fin (s + 1))) (Counts.constant t 0)
    have htrue := output_of_fixed_table s (fun x w => g x (Fin.cons true w))
      (fun w => hg (Fin.cons true w)) u tail hu htail
    have hfalse := output_of_fixed_table s (fun x w => g x (Fin.cons false w))
      (fun w => hg (Fin.cons false w)) u tail hu htail
    refine (Writes.branch hbit htrue hfalse).eq fun y => ?_
    cases hb : v y 0
    · simp only [Bool.false_eq_true, ite_false]
      congr 1
      rw [← Fin.cons_self_tail (v y), hb]
      rfl
    · simp only [ite_true]
      congr 1
      rw [← Fin.cons_self_tail (v y), hb]
      rfl

/-- Fixed-`s` polynomial-time runtime theorem (A6): when the component count `s`
is fixed and each component bound `a x i` is polynomial-time writable in unary,
both the full DP table and the final value `(Memo.solve (g x) (a x)).table (Memo.last (a x))`
are computed by a single `FinTM2` in time polynomial in `|(input x)|`. -/
theorem fixed_runtime {X : Type} {input : X → List Bool}
    (s : Nat) (a : X → Point (Fin s)) (g : X → Transcript s → Bool)
    (ha : ∀ i : Fin s, Counts input (fun x => a x i))
    (hg : OutputEvaluator input (fun _ => s) g) :
    Writes input (fun x => encodeTable (solveTable (g x) (a x))) ∧
    Counts input (fun x => (Memo.solve (g x) (a x)).table (Memo.last (a x))) ∧
    TimedCount input (fun x => (Memo.solve (g x) (a x)).table (Memo.last (a x)))
      (fun x => (input x).length) := by
  obtain ⟨htbl, _, hmemo, htimed⟩ := uniform_runtime (fixed_uniform s a g ha hg)
  exact ⟨htbl, hmemo, htimed⟩

/-- Fixed-`s` end-to-end connection to `IsComponentRank` and `SATQueryCertificate.Generator`:
a single polynomial-time `FinTM2` outputs the exact component rank in unary. -/
theorem fixed_component_rank_runtime {X : Type} {input : X → List Bool}
    (s : Nat) (n : X → Fin s → Nat) (G : ∀ x (i : Fin s), SignedDAG (n x i))
    (vertex : ∀ x (i : Fin s), Fin (n x i))
    (a : X → Point (Fin s))
    (hrank : ∀ x i, IsRank (G x i) (fun t => t (vertex x i)) (topSystem (n x i)) (a x i))
    (ha : ∀ i : Fin s, Counts input (fun x => a x i))
    (g : X → Transcript s → Bool)
    (hg : OutputEvaluator input (fun _ => s) g) :
    ∃ M : Generator, ∀ x,
      M.generate (input x) =
        List.replicate ((Memo.solve (g x) (a x)).table (Memo.last (a x))) true ∧
      IsComponentRank (G x) (vertex x) (g x) (M.generate (input x)).length := by
  obtain ⟨_, ⟨M, hM⟩, _⟩ := fixed_runtime s a g ha hg
  refine ⟨M, fun x => ⟨hM x, ?_⟩⟩
  rw [hM x, List.length_replicate]
  exact Memo.rank (g x) (vertex x) (hrank x)

/-- Variable-`s` end-to-end connection to `ComponentLayout` and `IsRank` under
`paddedInput`: a single `FinTM2` computes the exact interleaved disjoint-union
alternation rank in time polynomial in `|input x| + ∏ i, (a x i + 1)`. -/
theorem padded_layout_rank_runtime {X : Type} {input : X → List Bool}
    (I : X → Instance) (h : UniformRaw input I)
    (n : ∀ x, Fin (I x).components → Nat) (N : X → Nat)
    (L : ∀ x, ComponentLayout (Fin (I x).components) (n x) (N x))
    (G : ∀ x (i : Fin (I x).components), SignedDAG (n x i))
    (vertex : ∀ x (i : Fin (I x).components), Fin (n x i))
    (hrank : ∀ x i,
      IsRank (G x i) (fun t => t (vertex x i)) (topSystem (n x i)) ((I x).bound i)) :
    ∃ (M : Generator) (P : Polynomial Nat), ∀ x,
      let r := (Memo.solve (I x).output (I x).bound).table (Memo.last (I x).bound)
      M.generate (paddedInput input I x) = List.replicate r true ∧
      IsRank ((L x).graph (G x)) ((L x).output (vertex x) (I x).output) (topSystem (N x)) r ∧
      Nonempty (TM2OutputsInTime M.machine
        (cast (congrArg List M.inputBool.symm) (paddedInput input I x))
        (some (cast (congrArg List M.outputBool.symm) (List.replicate r true)))
        (P.eval ((input x).length + gridSize (I x).components (I x).bound))) := by
  obtain ⟨_, _, M, P, hMP⟩ := padded_runtime h
  refine ⟨M, P, fun x => ?_⟩
  obtain ⟨hgen, hrun⟩ := hMP x
  refine ⟨hgen, ?_, hrun⟩
  rw [Memo.table]
  exact ((L x).disjoint_graph_grid_formula (G x) (vertex x) (I x).output (I x).bound
    (hrank x) _).mpr (is_grid_value (I x).output (I x).bound)

/-- Standalone fixed-`s` polynomial-time theorem on the concrete encoding
`encodeFixed a g` (framed unary bounds and `2 ^ s`-bit truth table): a single
`FinTM2` computes `(Memo.solve g a).table (Memo.last a)` in time polynomial in
`totalBudget a = ∑ i, a i` (as well as in `|(encodeFixed a g)|`). -/
theorem fixed_encoded_runtime (s : Nat) :
    let inp : Point (Fin s) × (Transcript s → Bool) → List Bool := fun p => encodeFixed p.1 p.2
    TimedCount inp
      (fun p => (Memo.solve p.2 p.1).table (Memo.last p.1))
      (fun p => totalBudget p.1) ∧
    ∃ M : Generator, ∀ (a : Point (Fin s)) (g : Transcript s → Bool),
      M.generate (encodeFixed a g) =
        List.replicate ((Memo.solve g a).table (Memo.last a)) true := by
  let inp : Point (Fin s) × (Transcript s → Bool) → List Bool := fun p => encodeFixed p.1 p.2
  obtain ⟨hbds, htt⟩ := read_frame (s := inp)
    (w := fun p => encodeTable (List.ofFn p.1))
    (r := fun p => encodeTruthTable p.2)
    (Writes.input inp)
  have ha : ∀ i : Fin s, Counts inp (fun p => p.1 i) := by
    intro i
    have hlen : Counts inp (fun p => (List.ofFn p.1).length) :=
      (Counts.constant inp s).same fun _ => by simp
    refine (counts_lookupTable hbds hlen (Counts.constant inp i.val)).same
      fun p => ?_
    have hi : i.val < (List.ofFn p.1).length := by simp
    rw [List.getElem?_eq_getElem hi, List.getElem_ofFn, Option.getD_some]
  have htab : ∀ v : Transcript s, Tests inp (fun p => p.2 v) := by
    intro v
    refine (htt.bit (Counts.constant inp (binaryValue v))).same fun p => ?_
    have hv : binaryValue v < (encodeTruthTable p.2).length := by
      simp [encodeTruthTable, binary_bound v]
    rw [List.getElem?_eq_getElem hv, Option.getD_some]
    simp [encodeTruthTable, encode_binaryValue]
  obtain ⟨_, hmemo, _⟩ := fixed_runtime s Prod.fst Prod.snd ha (output_of_fixed_table s Prod.snd htab)
  have hsum_ofFn : ∀ a : Point (Fin s),
      ((List.ofFn a).map fun v => 2 * v + 1).sum = 2 * totalBudget a + s := by
    intro a
    rw [List.map_ofFn, List.sum_ofFn]
    unfold Function.comp totalBudget
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  let Q : Polynomial Nat := Polynomial.C 4 * Polynomial.X + Polynomial.C (2 * s + 1 + 2 ^ s)
  have hle : ∀ p : Point (Fin s) × (Transcript s → Bool),
      (inp p).length ≤ Q.eval (totalBudget p.1) := by
    intro p
    simp only [inp, encodeFixed, frame, encodeTruthTable, Q, List.length_append, unary_length,
      encodeTable_length, hsum_ofFn, List.length_ofFn,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  obtain ⟨M, hM⟩ := hmemo
  exact ⟨counts_to_timed ⟨M, hM⟩ Q hle, M, fun a g => hM (a, g)⟩

end NPOracle.ComponentGrid.Runtime
