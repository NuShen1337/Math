import Theoretical.Machines.Circuits.UnboundedFormulaModel
import Theoretical.Machines.Circuits.BinaryFormula

namespace NPOracle.UnboundedFormula

variable {α : Type}

@[simp] theorem eval_literal (v : α → Bool) (b : Bool) : (literal b).eval v = b := rfl
@[simp] theorem eval_input (v : α → Bool) (a : α) : (input a).eval v = v a := rfl
@[simp] theorem eval_neg (v : α → Bool) (p : UnboundedFormula α) : (neg p).eval v = !(p.eval v) := rfl

@[simp] theorem eval_all {n : Nat} (v : α → Bool) (f : Fin n → UnboundedFormula α) :
    (all f).eval v = true ↔ ∀ i, (f i).eval v = true := by
  simp [eval, lower, List.all_eq_true, Function.comp_def]

@[simp] theorem eval_any {n : Nat} (v : α → Bool) (f : Fin n → UnboundedFormula α) :
    (any f).eval v = true ↔ ∃ i, (f i).eval v = true := by
  simp [eval, lower, List.any_eq_true, Function.comp_def]

@[simp] theorem eval_both (p q : UnboundedFormula α) (v : α → Bool) :
    (both p q).eval v = (p.eval v && q.eval v) := by
  apply Bool.eq_iff_iff.mpr
  simp [both, Fin.forall_fin_succ]

@[simp] theorem eval_either (p q : UnboundedFormula α) (v : α → Bool) :
    (either p q).eval v = (p.eval v || q.eval v) := by
  apply Bool.eq_iff_iff.mpr
  simp [either, Fin.exists_fin_succ]

@[simp] theorem eval_agree (p q : UnboundedFormula α) (v : α → Bool) :
    (agree p q).eval v = !(Bool.xor (p.eval v) (q.eval v)) := by
  cases hp : p.eval v <;> cases hq : q.eval v <;> simp [agree, hp, hq]

@[simp] theorem eval_xor (p q : UnboundedFormula α) (v : α → Bool) :
    (xor p q).eval v = Bool.xor (p.eval v) (q.eval v) := by
  cases hp : p.eval v <;> cases hq : q.eval v <;> simp [xor, hp, hq]

@[simp] theorem eval_select (p q r : UnboundedFormula α) (v : α → Bool) :
    (select p q r).eval v = (if p.eval v then q.eval v else r.eval v) := by
  cases h : p.eval v <;> simp [select, h]

private theorem sum_map_le {β : Type} (xs : List β) (f : β → Nat) (b : Nat)
    (h : ∀ i ∈ xs, f i ≤ b) : (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := h i List.mem_cons_self
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem max_map_le {β : Type} (xs : List β) (f : β → Nat) (b : Nat)
    (h : ∀ i ∈ xs, f i ≤ b) : (xs.map f).foldr max 0 ≤ b := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    exact max_le (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem size_all_le {n : Nat} (f : Fin n → UnboundedFormula α) (b : Nat)
    (h : ∀ i, (f i).size ≤ b) : (all f).size ≤ 1 + n * b := by
  simpa only [size, List.length_finRange] using
    Nat.add_le_add_left (sum_map_le (List.finRange n) _ b (fun i _ => h i)) 1

theorem size_any_le {n : Nat} (f : Fin n → UnboundedFormula α) (b : Nat)
    (h : ∀ i, (f i).size ≤ b) : (any f).size ≤ 1 + n * b := by
  simpa only [size, List.length_finRange] using
    Nat.add_le_add_left (sum_map_le (List.finRange n) _ b (fun i _ => h i)) 1

theorem depth_all_le {n : Nat} (f : Fin n → UnboundedFormula α) (b : Nat)
    (h : ∀ i, (f i).depth ≤ b) : (all f).depth ≤ 1 + b :=
  Nat.add_le_add_left (max_map_le (List.finRange n) _ b (fun i _ => h i)) 1

theorem depth_any_le {n : Nat} (f : Fin n → UnboundedFormula α) (b : Nat)
    (h : ∀ i, (f i).depth ≤ b) : (any f).depth ≤ 1 + b :=
  Nat.add_le_add_left (max_map_le (List.finRange n) _ b (fun i _ => h i)) 1

@[simp] theorem size_both (p q : UnboundedFormula α) : (both p q).size = 1 + (p.size + q.size) := by
  simp [both, size, List.finRange_succ]

@[simp] theorem size_either (p q : UnboundedFormula α) : (either p q).size = 1 + (p.size + q.size) := by
  simp [either, size, List.finRange_succ]

@[simp] theorem depth_both (p q : UnboundedFormula α) : (both p q).depth = 1 + max p.depth q.depth := by
  simp [both, depth, List.finRange_succ]

@[simp] theorem depth_either (p q : UnboundedFormula α) : (either p q).depth = 1 + max p.depth q.depth := by
  simp [either, depth, List.finRange_succ]

@[simp] theorem size_neg (p : UnboundedFormula α) : (neg p).size = 1 + p.size := rfl
@[simp] theorem depth_neg (p : UnboundedFormula α) : (neg p).depth = 1 + p.depth := rfl
@[simp] theorem size_literal (b : Bool) : (literal (α := α) b).size = 1 := rfl
@[simp] theorem depth_literal (b : Bool) : (literal (α := α) b).depth = 0 := rfl
@[simp] theorem size_input (a : α) : (input a).size = 1 := rfl
@[simp] theorem depth_input (a : α) : (input a).depth = 0 := rfl

theorem size_agree (p q : UnboundedFormula α) : (agree p q).size = 5 + 2 * p.size + 2 * q.size := by
  simp only [agree, size_either, size_both, size_neg]
  omega

theorem size_select (p q r : UnboundedFormula α) : (select p q r).size = 4 + 2 * p.size + q.size + r.size := by
  simp only [select, size_either, size_both, size_neg]
  omega

theorem depth_agree_le (p q : UnboundedFormula α) : (agree p q).depth ≤ 3 + max p.depth q.depth := by
  simp only [agree, depth_either, depth_both, depth_neg]
  omega

theorem depth_select_le (p q r : UnboundedFormula α) :
    (select p q r).depth ≤ 3 + max p.depth (max q.depth r.depth) := by
  simp only [select, depth_either, depth_both, depth_neg]
  omega

private theorem binary_lt_iff {n : Nat} (a b : Transcript n) : binaryValue a < binaryValue b ↔
    ∃ i, a i = false ∧ b i = true ∧ ∀ j, j < i → a j = b j := by
  constructor
  · intro h
    have hne : a ≠ b := fun he => Nat.ne_of_lt h (congrArg binaryValue he)
    obtain ⟨i, hi, hp⟩ := first_disagreement hne
    have ha : a i = false := by
      cases ha : a i
      · rfl
      · have hb : b i = false := Bool.eq_false_iff.mpr fun hb => hi (ha.trans hb.symm)
        exact (Nat.not_lt_of_ge (binary_rises hb ha hp.symm).le h).elim
    have hb : b i = true := by
      cases hb : b i
      · exact (hi (ha.trans hb.symm)).elim
      · rfl
    exact ⟨i, ha, hb, fun j hj => earlier_agree hp j hj⟩
  · rintro ⟨i, ha, hb, h⟩
    exact binary_rises ha hb (prefix_congr h)

theorem wordLt_correct {n : Nat} (bits : Fin n → UnboundedFormula α) (bound : Nat) (v : α → Bool) :
    (wordLt bits bound).eval v = true ↔ binaryValue (fun i => (bits i).eval v) < bound := by
  by_cases hbound : 2 ^ n ≤ bound
  · simp only [wordLt, ite_eq_left hbound, eval_literal, true_iff]
    exact (binary_bound _).trans_le hbound
  · have hn : bound < 2 ^ n := Nat.lt_of_not_ge hbound
    have hterm (i : Fin n) : (ltTerm bits bound i).eval v = true ↔
        (bits i).eval v = false ∧ binaryTranscript n bound i = true ∧
          ∀ j, j < i → (bits j).eval v = binaryTranscript n bound j := by
      by_cases hi : binaryTranscript n bound i = true
      · have hp (j : Fin n) :
            (if j < i then (if binaryTranscript n bound j then bits j else .neg (bits j)) else .literal true :
              UnboundedFormula α).eval v = true ↔ (j < i → (bits j).eval v = binaryTranscript n bound j) := by
          by_cases hj : j < i
          · cases binaryTranscript n bound j <;> simp [hj]
          · simp [hj]
        simp [ltTerm, hi, hp]
      · simp [ltTerm, hi]
    simp only [wordLt, ite_eq_right hbound, eval_any, hterm]
    rw [← binary_lt_iff, binaryValue_encode, Nat.mod_eq_of_lt hn]

private theorem borrow_correct {n : Nat} (bits : Fin n → UnboundedFormula α) (i : Fin n) (v : α → Bool) :
    (borrow bits i).eval v = true ↔ ∀ j, i < j → (bits j).eval v = false := by
  rw [borrow, eval_all]
  refine forall_congr' fun j => ?_
  by_cases hj : i < j <;> simp [hj]

/-- The suffix carry gives the same bits as the recursive subtract-one
formula, including the wrap to all ones on input zero. -/
theorem wordPred_correct {n : Nat} (bits : Fin n → UnboundedFormula α) (i : Fin n) (v : α → Bool) :
    (wordPred bits i).eval v = (BoolFormula.wordPred (fun j => (bits j).lower) i).eval v := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      have hborrow : (borrow bits (Fin.last n)).eval v = true :=
        (borrow_correct _ _ _).mpr fun j hj => (not_lt_of_ge j.le_last hj).elim
      rw [BoolFormula.wordPred, Fin.lastCases_last]
      change (wordPred bits (Fin.last n)).eval v = !((bits (Fin.last n)).eval v)
      simp [wordPred, hborrow]
    | cast i =>
      let high (j : Fin n) := bits j.castSucc
      let low := (bits (Fin.last n)).eval v
      have hb : (borrow bits i.castSucc).eval v = ((borrow high i).eval v && !low) := by
        apply Bool.eq_iff_iff.mpr
        simp only [borrow_correct, Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · intro h
          exact ⟨fun j hj => h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj), h _ (Fin.castSucc_lt_last i)⟩
        · rintro ⟨h, hl⟩ j
          induction j using Fin.lastCases with
          | last => exact fun _ => hl
          | cast j => exact fun hj => h j (Fin.castSucc_lt_castSucc_iff.mp hj)
      have hp := ih high i
      have hl : low = ((bits (Fin.last n)).lower).eval v := rfl
      rw [wordPred, eval_xor, hb, BoolFormula.wordPred, Fin.lastCases_castSucc, BoolFormula.eval_select, ← hl]
      cases hlow : low with
      | false =>
        rw [← hp]
        simp [wordPred, high]
      | true => simp [eval]

theorem wordLt_size {n : Nat} (bits : Fin n → UnboundedFormula α) (bound b : Nat)
    (h : ∀ i, (bits i).size ≤ b) : (wordLt bits bound).size ≤ 1 + n * (3 + b + n * (b + 1)) := by
  unfold wordLt
  split
  · simp [size]
  · apply size_any_le
    intro i
    unfold ltTerm
    split
    · have hp : (all (fun j : Fin n => if j < i then
          (if binaryTranscript n bound j then bits j else .neg (bits j)) else .literal true)).size ≤
          1 + n * (b + 1) := by
        apply size_all_le
        intro j
        have hj := h j
        split
        · split
          · omega
          · rw [size_neg]; omega
        · simp [size]
      have hi := h i
      simp only [size_both, size_neg]
      omega
    · simp only [size]; omega

theorem wordLt_depth {n : Nat} (bits : Fin n → UnboundedFormula α) (bound b : Nat)
    (h : ∀ i, (bits i).depth ≤ b) : (wordLt bits bound).depth ≤ 4 + b := by
  unfold wordLt
  split
  · simp [depth]
  · refine (depth_any_le _ (3 + b) ?_).trans (by omega)
    intro i
    unfold ltTerm
    split
    · have hp : (all (fun j : Fin n => if j < i then
          (if binaryTranscript n bound j then bits j else .neg (bits j)) else .literal true)).depth ≤
          1 + (1 + b) := by
        apply depth_all_le
        intro j
        have hj := h j
        split
        · split
          · omega
          · rw [depth_neg]; omega
        · simp [depth]
      have hi := h i
      simp only [depth_both, depth_neg]
      omega
    · simp [depth]

theorem wordPred_size {n : Nat} (bits : Fin n → UnboundedFormula α) (i : Fin n) (b : Nat)
    (h : ∀ j, (bits j).size ≤ b) : (wordPred bits i).size ≤ 7 + 2 * b + 2 * (n * (b + 1)) := by
  have hp : (borrow bits i).size ≤ 1 + n * (b + 1) := by
    unfold borrow
    apply size_all_le
    intro j
    have hj := h j
    split <;> simp only [size] <;> omega
  have hi := h i
  simp only [wordPred, xor, size_either, size_both, size_neg]
  omega

theorem wordPred_depth {n : Nat} (bits : Fin n → UnboundedFormula α) (i : Fin n) (b : Nat)
    (h : ∀ j, (bits j).depth ≤ b) : (wordPred bits i).depth ≤ 5 + b := by
  have hp : (borrow bits i).depth ≤ 1 + (1 + b) := by
    unfold borrow
    apply depth_all_le
    intro j
    have hj := h j
    split <;> simp only [depth] <;> omega
  have hi := h i
  simp only [wordPred, xor, depth_either, depth_both, depth_neg]
  omega

end NPOracle.UnboundedFormula
