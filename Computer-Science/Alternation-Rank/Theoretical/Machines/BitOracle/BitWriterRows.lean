import Theoretical.Machines.BitOracle.BitWriterLoop

namespace NPOracle.BitEmit

variable {A B : Type} {s : A → List Bool}

/-- Each row has a computable length and admits queries at arbitrary
computed offsets. Out of range queries have the empty answer. -/
structure Access (s : A → List Bool) (rows : A → List (List Bool)) : Prop where
  length : Counts s (fun a => (rows a).length)
  get : ∀ i : A → Nat, Counts s i → Writes s (fun a => ((rows a)[i a]?).getD [])

namespace Access

theorem nil : Access s (fun _ => []) :=
  ⟨Counts.constant _ 0, fun i _ => (Writes.fixed _ []).eq (fun _ => by simp)⟩

theorem single {f : A → List Bool} (h : Writes s f) : Access s (fun a => [f a]) := by
  refine ⟨Counts.constant _ 1, fun i hi => ?_⟩
  refine (Writes.branch (hi.lt (Counts.constant _ 1)) h (Writes.fixed _ [])).eq fun a => ?_
  simp only [decide_eq_true_eq]
  cases i a <;> simp

theorem append {f g : A → List (List Bool)} (hf : Access s f) (hg : Access s g) :
    Access s (fun a => f a ++ g a) := by
  refine ⟨(hf.length.add hg.length).eq (fun _ => by simp), fun i hi => ?_⟩
  refine (Writes.branch (hi.lt hf.length) (hf.get _ hi) (hg.get _ (hi.sub hf.length))).eq fun a => ?_
  by_cases h : i a < (f a).length
  · simp [List.getElem?_append_left h, h]
  · simp [List.getElem?_append_right (Nat.le_of_not_lt h), h]

theorem map (xs : List B) (f : A → B → List Bool) (h : ∀ b, Writes s (fun a => f a b)) :
    Access s (fun a => xs.map (f a)) := by
  induction xs with
  | nil => exact nil
  | cons b xs ih => exact (single (h b)).append ih

theorem flatMap (xs : List B) (f : A → B → List (List Bool)) (h : ∀ b, Access s (fun a => f a b)) :
    Access s (fun a => xs.flatMap (f a)) := by
  induction xs with
  | nil => exact nil
  | cons b xs ih => exact (h b).append ih

private theorem get_block (xs : List B) (f : B → List (List Bool)) (k : Nat)
    (len : ∀ b, (f b).length = k) (j r : Nat) (hj : j < xs.length) (hr : r < k) :
    (xs.flatMap f)[r+k*j]? = (f xs[j])[r]? := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons b xs ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, List.getElem?_append_left (by rw [len]; exact hr)]
      rfl
    | succ j =>
      rw [Nat.mul_succ, ← Nat.add_assoc, List.getElem?_append_right (by rw [len]; omega),
        len, Nat.add_sub_cancel, ih j (by simpa using hj)]
      rfl

/-- A variable number of fixed-width rows. The row writer can be
specialized to any computable valid row number. -/
theorem blocks {n : A → Nat} (hn : Counts s n) (hnpos : ∀ a, 0 < n a)
    (k : Nat) (f : (a : A) → Fin (n a) → List (List Bool))
    (len : ∀ a i, (f a i).length = k)
    (h : ∀ j : (a : A) → Fin (n a), Counts s (fun a => (j a).val) → Access s (fun a => f a (j a))) :
    Access s (fun a => (List.finRange (n a)).flatMap (f a)) := by
  have size (a : A) : ((List.finRange (n a)).flatMap (f a)).length = n a * k := by
    simp [List.length_flatMap, len]
  have hl := hn.mul (Counts.constant s k)
  refine ⟨hl.eq (fun _ => by simp only [size]), fun i hi => ?_⟩
  let j (a : A) : Fin (n a) := ⟨(i a / k) % n a, Nat.mod_lt _ (hnpos a)⟩
  have hj := h j ((hi.div (Counts.constant _ k)).mod hn)
  refine (Writes.branch (hi.lt hl) (hj.get _ (hi.mod (Counts.constant _ k)))
    (Writes.fixed _ [])).eq fun a => ?_
  by_cases hit : i a < n a * k
  · have hk : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at hit
    have hj' := (Nat.div_lt_iff_lt_mul hk).mpr hit
    have q := get_block (List.finRange (n a)) (f a) k (len a) (i a / k) (i a % k)
      (by simpa using hj') (Nat.mod_lt _ hk)
    rw [Nat.mod_add_div, List.getElem_finRange] at q
    simp only [decide_eq_true_eq, hit, ite_true, q, j, Nat.mod_eq_of_lt hj']
    rfl
  · have miss : ((List.finRange (n a)).flatMap (f a)).length ≤ i a := by rw [size]; omega
    simp [hit, List.getElem?_eq_none miss]

end Access
end NPOracle.BitEmit
