import Paper.Propagation

namespace NPOracle

variable {n : Nat} {G : SignedDAG n}

private theorem sum_le {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem total_le {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    total f ≤ total g := sum_le _ fun i _ => h i

theorem total_const {n : Nat} (k : Nat) : total (fun _ : Fin n => k) = n * k := by
  simp [total, List.map_const']

theorem total_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    total f = f 0 + total (fun i : Fin n => f i.succ) := by
  simp [total, List.finRange_succ, Function.comp_def]

theorem total_initial {n : Nat} (m w : Nat) :
    total (fun i : Fin n => if i.val < m then w else 0) = min n m * w := by
  induction n generalizing m with
  | zero => simp [total]
  | succ n ih =>
    cases m with
    | zero => simp [total_const]
    | succ m =>
      simp [total_succ, ih, Nat.add_comm, Nat.succ_min_succ, Nat.succ_mul]

theorem total_zero {k : Nat} : total (fun _ : Fin k => 0) = 0 := by
  unfold total
  generalize List.finRange k = l
  induction l <;> simp_all

private theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

theorem total_add {k : Nat} (f g : Fin k → Nat) :
    total (fun i => f i + g i) = total f + total g := listSum_add _ f g

theorem total_swap {k l : Nat} (f : Fin k → Fin l → Nat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  unfold total at *
  generalize List.finRange k = xs
  generalize List.finRange l = ys
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        Nat.zero_add] using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at *
    rw [ih]
    exact (listSum_add ys (f x) (fun j => (xs.map (fun i => f i j)).sum)).symm

theorem term_le_total {k : Nat} (f : Fin k → Nat) (i : Fin k) : f i ≤ total f := by
  unfold total
  have hi : i ∈ List.finRange k := List.mem_finRange i
  generalize List.finRange k = xs at hi ⊢
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    simp only [List.mem_cons] at hi
    simp only [List.map_cons, List.sum_cons]
    cases hi with
    | inl he => subst j; omega
    | inr h => have := ih h; omega

theorem indicator_true {p : Prop} {w : Nat} (h : p) : indicator p w = w := by
  simp [indicator, h]

theorem indicator_false {p : Prop} {w : Nat} (h : ¬ p) : indicator p w = 0 := by
  simp [indicator, h]

noncomputable def pathWeight (G : SignedDAG n) (i : Fin n) : Nat :=
  letI := Classical.propDecidable
  1 + total fun j => if _h : Derived G i j then pathWeight G j else 0
termination_by n - i.val
decreasing_by have := derived_lt _h; omega

theorem pathWeight_equation (G : SignedDAG n) : WeightEquation G (pathWeight G) := by
  intro i
  rw [pathWeight.eq_1 G i]
  rfl

theorem weight_pos {w : Fin n → Nat} (hw : WeightEquation G w) (i : Fin n) : 0 < w i := by
  rw [hw i]
  omega

theorem weight_unique {w v : Fin n → Nat} (hw : WeightEquation G w)
    (hv : WeightEquation G v) : w = v := by
  suffices h : ∀ k (i : Fin n), n - i.val = k → w i = v i from funext fun i => h _ i rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    rw [hw i, hv i]
    congr 1
    apply congrArg total
    funext j
    by_cases h : Derived G i j
    · have hj := derived_lt h
      rw [indicator_true h, indicator_true h, ih _ (by omega) j rfl]
    · simp only [indicator_false h]

def Spurious (a b : Transcript n) (i : Fin n) : Prop :=
  a i = false ∧ b i = true

theorem score_balance (w : Fin n → Nat) (a b : Transcript n) :
    score w b + total (fun i => indicator (Omitted a b i) (w i)) =
      score w a + total (fun i => indicator (Spurious a b i) (w i)) := by
  unfold score
  rw [← total_add, ← total_add]
  congr 1
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb, indicator, Omitted, Spurious]

theorem score_margin {w : Fin n → Nat} (hw : WeightEquation G w)
    {F : System n} (hF : Respects G F) {a b : Transcript n} (ha : Runs F a)
    (hb : Certified F b) :
    score w b + total (fun i => indicator (Omitted a b i) 1) ≤ score w a := by
  let charge (i j : Fin n) := indicator (Omitted a b i ∧ Derived G i j) (w j)
  have hcover : total (fun j => indicator (Spurious a b j) (w j)) ≤
      total (fun j => total (fun i => charge i j)) := by
    apply total_le
    intro j
    by_cases h : Spurious a b j
    · obtain ⟨i, hai, hbi, hd⟩ := error_propagation hF ha hb j h.1 h.2
      have hcharge : charge i j = w j := indicator_true ⟨⟨hai, hbi⟩, hd⟩
      rw [indicator_true h, ← hcharge]
      exact term_le_total (fun i => charge i j) i
    · simp [indicator_false h]
  rw [total_swap] at hcover
  have hrow : ∀ i, indicator (Omitted a b i) (w i) =
      indicator (Omitted a b i) 1 + total (charge i) := by
    intro i
    by_cases hi : Omitted a b i
    · rw [indicator_true hi, indicator_true hi, hw i]
      congr 1
      apply congrArg total
      funext j
      simp [charge, hi]
    · have hz : charge i = fun _ => 0 := by
        funext j
        exact indicator_false (fun h => hi h.1)
      simp [indicator_false hi, hz, total_zero]
  have ht := congrArg total (funext hrow)
  rw [total_add] at ht
  change _ ≤ total (fun i => total (charge i)) at hcover
  have := score_balance w a b
  omega

theorem score_le_weight (w : Fin n → Nat) (x : Transcript n) : score w x ≤ total w := by
  apply total_le
  intro i
  cases x i <;> simp

end NPOracle
