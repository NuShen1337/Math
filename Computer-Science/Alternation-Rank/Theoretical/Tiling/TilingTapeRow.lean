import Theoretical.Tiling.TilingTapeRowModel

namespace NPOracle.GridTiling.TapeRow

variable {Q : Type} {n : Nat}

private theorem after_propagates {row : Fin (n + 1) → HeadPosition Q} (ok : WellFormed row)
    (i j : Fin (n + 1)) (ordered : i ≤ j) (atAfter : row i = .after) : row j = .after := by
  obtain ⟨b, fits⟩ := j
  induction b with
  | zero =>
      have eq : i = ⟨0, fits⟩ := Fin.ext (Nat.eq_zero_of_le_zero ordered)
      exact eq ▸ atAfter
  | succ b ih =>
      let prev : Fin (n + 1) := ⟨b, by omega⟩
      by_cases motion : i.val ≤ b
      · have hp := ih prev.isLt motion
        have edge := ok.adjacent prev ⟨b + 1, fits⟩ rfl
        rw [hp] at edge
        cases target : row ⟨b + 1, fits⟩ <;> simp [target, neighboring] at edge ⊢
      · have eq : i = ⟨b + 1, fits⟩ := Fin.ext (by
          change i.val = b + 1
          change i.val ≤ b + 1 at ordered
          omega)
        exact eq ▸ atAfter

private theorem after_head {row : Fin (n + 1) → HeadPosition Q} (ok : WellFormed row)
    {i j : Fin (n + 1)} {q : Q} (eq : row i = .head q) (ordered : i < j) :
    row j = .after := by
  let next : Fin (n + 1) := ⟨i.val + 1, (Nat.succ_le_of_lt ordered).trans_lt j.isLt⟩
  have edge := ok.adjacent i next rfl
  rw [eq] at edge
  have target : row next = .after := by
    cases h : row next <;> simp [neighboring, h] at edge ⊢
  exact after_propagates ok next j (Nat.succ_le_of_lt ordered) target

private theorem has_head {row : Fin (n + 1) → HeadPosition Q} (ok : WellFormed row) :
    ∃ i q, row i = .head q := by
  by_contra empty
  have allBefore (i : Fin (n + 1)) : row i = .before := by
    obtain ⟨a, fits⟩ := i
    induction a with
    | zero =>
        have hFirst : row ⟨0, fits⟩ ≠ .after := ok.first
        cases h : row ⟨0, fits⟩ with
        | before => rfl
        | head q => exact (empty ⟨_, q, h⟩).elim
        | after => exact (hFirst h).elim
    | succ a ih =>
        let prev : Fin (n + 1) := ⟨a, by omega⟩
        have edge := ok.adjacent prev ⟨a + 1, fits⟩ rfl
        rw [ih prev.isLt] at edge
        cases h : row ⟨a + 1, fits⟩ with
        | before => rfl
        | head q => exact (empty ⟨_, q, h⟩).elim
        | after => simp [neighboring, h] at edge
  exact ok.last (allBefore (Fin.last n))

/-- The local horizontal rules and endpoint conditions force one head
position, with before and after markers on the two sides of that head. -/
theorem wellFormed_shape (row : Fin (n + 1) → HeadPosition Q) (ok : WellFormed row) :
    ∃ i q, row = headPosition i q := by
  obtain ⟨head, state, atHead⟩ := has_head ok
  refine ⟨head, state, funext fun cell => ?_⟩
  by_cases left : cell < head
  · have before : row cell = .before := by
      cases here : row cell with
      | before => rfl
      | head q =>
        have impossible := after_head ok here left
        rw [atHead] at impossible
        contradiction
      | after =>
        have impossible := after_propagates ok cell head left.le here
        rw [atHead] at impossible
        contradiction
    simp [headPosition, left, before]
  by_cases eq : cell = head
  · subst cell
    simp [headPosition, atHead]
  · have right : head < cell := lt_of_le_of_ne (le_of_not_gt left) (Ne.symm eq)
    simp [headPosition, left, eq, after_head ok atHead right]

theorem headPosition_wellFormed (head : Fin (n + 1)) (state : Q) :
    WellFormed (headPosition head state) := by
  constructor
  · intro h
    have loc : (0 : Fin (n + 1)) ≤ head := Fin.zero_le _
    by_cases eq : (0 : Fin (n + 1)) = head
    · simp [headPosition, eq] at h
    · simp [headPosition, lt_of_le_of_ne loc eq] at h
  · unfold headPosition
    rw [ite_eq_right (not_lt_of_ge (Fin.le_last _))]
    split <;> simp
  · intro i j adjacent
    have step : i < j := by change i.val < j.val; omega
    by_cases left : i < head
    · by_cases later : j < head
      · simp [headPosition, left, later, neighboring]
      · have eq : j = head := Fin.ext (by
          change i.val < head.val at left
          have upper : head.val ≤ j.val := le_of_not_gt later
          omega)
        simp [headPosition, left, eq, neighboring]
    · by_cases eq : i = head
      · subst i
        simp [headPosition, step.not_gt, step.ne', neighboring]
      · have right : head < i := lt_of_le_of_ne (le_of_not_gt left) (Ne.symm eq)
        have later : head < j := right.trans step
        simp [headPosition, left, eq, later.not_gt, later.ne', neighboring]

theorem wellFormed_iff (row : Fin (n + 1) → HeadPosition Q) :
    WellFormed row ↔ ∃ i q, row = headPosition i q :=
  ⟨wellFormed_shape row, fun ⟨i, q, eq⟩ => eq.symm ▸ headPosition_wellFormed i q⟩

theorem unique_head (row : Fin (n + 1) → HeadPosition Q) (ok : WellFormed row) :
    ∃! cell : Fin (n + 1) × Q, row cell.1 = .head cell.2 := by
  obtain ⟨i, q, atHead⟩ := has_head ok
  refine ⟨(i, q), atHead, ?_⟩
  rintro ⟨j, p⟩ candidate
  have same : j = i := by
    by_contra different
    rcases lt_or_gt_of_ne different with left | right
    · have impossible := after_head ok candidate left
      rw [atHead] at impossible
      contradiction
    · have impossible := after_head ok atHead right
      rw [candidate] at impossible
      contradiction
  subst j
  exact Prod.ext rfl (HeadPosition.head.inj (candidate.symm.trans atHead))

end NPOracle.GridTiling.TapeRow
