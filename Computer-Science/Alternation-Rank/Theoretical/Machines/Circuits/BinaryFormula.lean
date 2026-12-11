import Theoretical.Machines.Circuits.BinaryFormulaModel
import Theoretical.Rank.RankCircuit
import Paper.CompleteNegative

namespace NPOracle.BoolFormula

variable {α : Type}

@[simp] theorem eval_select (test yes no : BoolFormula α) (x : α → Bool) :
    (select test yes no).eval x = (if test.eval x then yes.eval x else no.eval x) := by
  cases h : test.eval x <;> simp [select, eval, h]

@[simp] theorem eval_agree (a b : BoolFormula α) (x : α → Bool) :
    (agree a b).eval x = true ↔ a.eval x = b.eval x := by
  cases ha : a.eval x <;> cases hb : b.eval x <;> simp [agree, eval, ha, hb]

@[simp] theorem eval_any (xs : List (BoolFormula α)) (x : α → Bool) :
    (any xs).eval x = xs.any (eval x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change (y.eval x || (any ys).eval x) = (y.eval x || ys.any (eval x))
    rw [ih]

theorem size_any_le (xs : List (BoolFormula α)) (cost : Nat)
    (h : ∀ p ∈ xs, p.size ≤ cost) : (any xs).size ≤ 1 + xs.length * (cost + 1) := by
  induction xs with
  | nil => simp [any, size]
  | cons p xs ih =>
    have hp := h p List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change 1 + p.size + (any xs).size ≤ 1 + (xs.length + 1) * (cost + 1)
    rw [Nat.succ_mul]
    omega

theorem wordPred_value {n : Nat} (bits : Fin n → BoolFormula α) (x : α → Bool)
    (h : 0 < binaryValue (fun i => (bits i).eval x)) :
    binaryValue (fun i => (wordPred bits i).eval x) + 1 = binaryValue (fun i => (bits i).eval x) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 h).elim
  | succ n ih =>
    let high i := bits (Fin.castSucc i)
    let low := (bits (Fin.last n)).eval x
    have hx : (fun i => (bits i).eval x) = Fin.snoc (fun i => (high i).eval x) low :=
      (Fin.snoc_init_self _).symm
    have hp : (fun i => (wordPred bits i).eval x) =
        Fin.snoc (fun i => if low then (high i).eval x else (wordPred high i).eval x) (!low) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [wordPred, eval, low]
      | cast i => simp [wordPred, high, low]
    rw [hp, hx, binaryValue_snoc, binaryValue_snoc]
    rw [hx, binaryValue_snoc] at h
    cases hlow : low with
    | false =>
      simp only [hlow, Bool.not_false, bitValue, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ht := ih high (by omega)
      omega
    | true => simp [bitValue]

theorem wordPred_size {n : Nat} (bits : Fin n → BoolFormula α) (i : Fin n) (cost : Nat)
    (h : ∀ i, (bits i).size ≤ cost) : (wordPred bits i).size ≤ 1 + cost + n * (4 + 3 * cost) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hlast := h (Fin.last n)
    induction i using Fin.lastCases with
    | last => simp only [wordPred, Fin.lastCases_last, size]; omega
    | cast j =>
      have hj := h j.castSucc
      have ht := ih (fun k => bits k.castSucc) j (fun k => h k.castSucc)
      simp only [wordPred, Fin.lastCases_castSucc, select, size]
      rw [Nat.succ_mul]
      omega

theorem wordLt_correct {n : Nat} (bits : Fin n → BoolFormula α) (bound : Nat) (x : α → Bool) :
    (wordLt bits bound).eval x = true ↔ binaryValue (fun i => (bits i).eval x) < bound := by
  induction n generalizing bound with
  | zero => simp [wordLt, eval, binaryValue]
  | succ n ih =>
    by_cases hmax : 2 ^ (n + 1) ≤ bound
    · simp only [wordLt, ite_eq_left hmax, eval, true_iff]
      exact (binary_bound _).trans_le hmax
    · by_cases hcut : bound ≤ 2 ^ n
      · have ht := ih (fun i => bits i.succ) bound
        cases h : (bits 0).eval x with
        | false => simp [wordLt, hmax, hcut, eval, h, binaryValue, ht]
        | true => simp [wordLt, hmax, hcut, eval, h, binaryValue]; omega
      · have ht := ih (fun i => bits i.succ) (bound - 2 ^ n)
        have hb := binary_bound (fun i => (bits i.succ).eval x)
        cases h : (bits 0).eval x <;>
          simp [wordLt, hmax, hcut, eval, h, binaryValue, ht] <;> omega

theorem wordLt_size {n : Nat} (bits : Fin n → BoolFormula α) (bound cost : Nat)
    (h : ∀ i, (bits i).size ≤ cost) : (wordLt bits bound).size ≤ 1 + n * (2 + cost) := by
  induction n generalizing bound with
  | zero => simp [wordLt, size]
  | succ n ih =>
    rw [wordLt, Nat.succ_mul]
    have htail := ih (fun i => bits i.succ) bound (fun i => h i.succ)
    have htail' := ih (fun i => bits i.succ) (bound - 2 ^ n) (fun i => h i.succ)
    have hfirst := h 0
    split
    · simp [size]
    · split <;> simp only [size] <;> omega

private theorem wordAll_correct {n : Nat} (bits : Fin n → BoolFormula α)
    (value : Bool) (x : α → Bool) : (wordAll bits value).eval x = true ↔
      ∀ i, (bits i).eval x = value := by
  cases value <;> simp [wordAll, List.all_eq_true, Function.comp_def, eval]

private theorem binaryValue_eq_zero {n : Nat} (bits : Transcript n) :
    binaryValue bits = 0 ↔ ∀ i, bits i = false := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    rw [Fin.forall_fin_succ, ← ih]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos _
    cases h : bits 0 <;> simp [binaryValue, h]

private theorem binaryValue_eq_max {n : Nat} (bits : Transcript n) :
    binaryValue bits + 1 = 2 ^ n ↔ ∀ i, bits i = true := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    rw [Fin.forall_fin_succ, ← ih]
    have hb := binary_bound (fun i => bits i.succ)
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos _
    cases h : bits 0 <;> simp [binaryValue, h, Nat.pow_succ] <;> omega

theorem wordSuccessor_correct {n : Nat} (a b : Fin n → BoolFormula α) (x : α → Bool) :
    (wordSuccessor a b).eval x = true ↔
      binaryValue (fun i => (a i).eval x) + 1 = binaryValue (fun i => (b i).eval x) := by
  induction n with
  | zero => simp [wordSuccessor, eval, binaryValue]
  | succ n ih =>
    have ha := binary_bound (fun i => (a i.succ).eval x)
    have hb := binary_bound (fun i => (b i.succ).eval x)
    have hstep := ih (fun i => a i.succ) (fun i => b i.succ)
    cases hA : (a 0).eval x <;> cases hB : (b 0).eval x <;>
      simp only [wordSuccessor, eval, hA, hB, Bool.or_eq_true, Bool.and_eq_true,
        wordAll_correct, ← binaryValue_eq_zero, ← binaryValue_eq_max, hstep, binaryValue] <;>
      simp at * <;> omega

private theorem wordAll_size {n : Nat} (bits : Fin n → BoolFormula α) (value : Bool) (cost : Nat)
    (h : ∀ i, (bits i).size ≤ cost) : (wordAll bits value).size ≤ 1 + n * (cost + 2) := by
  unfold wordAll
  refine (size_all_le _ (cost + 1) ?_).trans (by rw [List.length_map, List.length_finRange])
  rintro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  have hi := h i
  cases value <;> simp [size] <;> omega

theorem wordSuccessor_size {n : Nat} (a b : Fin n → BoolFormula α) (cost : Nat)
    (ha : ∀ i, (a i).size ≤ cost) (hb : ∀ i, (b i).size ≤ cost) :
    (wordSuccessor a b).size ≤ 1 + n * (10 + 4 * cost + 2 * n * (cost + 2)) := by
  induction n with
  | zero => simp [wordSuccessor, size]
  | succ n ih =>
    let aTail (i : Fin n) := a i.succ
    let bTail (i : Fin n) := b i.succ
    have haTail (i : Fin n) := ha i.succ
    have hbTail (i : Fin n) := hb i.succ
    have u := ih aTail bTail haTail hbTail
    have v := wordAll_size aTail true cost haTail
    have w := wordAll_size bTail false cost hbTail
    have ha₀ := ha 0
    have hb₀ := hb 0
    change 1 + (1 + (1 + (1 + (a 0).size + (b 0).size)) + (wordSuccessor aTail bTail).size) +
        (1 + (1 + (1 + (a 0).size) + (b 0).size) + (1 + (wordAll aTail true).size +
          (wordAll bTail false).size)) ≤ _
    have hgrowth : 2 * n * (cost + 2) ≤ 2 * (n + 1) * (cost + 2) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ n))
    have hsteps : n * (cost + 2) + n * (cost + 2) ≤ 2 * (n + 1) * (cost + 2) := by
      calc
        _ = 2 * n * (cost + 2) := by ring
        _ ≤ _ := hgrowth
    have ht := Nat.mul_le_mul_left n (Nat.add_le_add_left hgrowth (10 + 4 * cost))
    rw [Nat.succ_mul]
    omega

end NPOracle.BoolFormula
