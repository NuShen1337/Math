import Paper.Height

namespace NPOracle

variable {v slots : Nat} {C : ConflictGraph v}

private theorem agree_active {a b : Option (Fin v)} (h : LabelsAgree a b = true) :
    a = b ∧ a.isSome = true := by
  cases a <;> cases b <;> simp_all [LabelsAgree]

private theorem self_agree (a : Option (Fin v)) : LabelsAgree a a = a.isSome := by
  cases a <;> simp [LabelsAgree]

private theorem conflict_none_right (C : ConflictGraph v) (a : Option (Fin v)) :
    LabelsConflict C a none = false := by cases a <;> rfl

private def diagonal (p q : Strategy slots v) : Nat :=
  total fun i => if LabelsAgree (p i) (q i) then 1 else 0

private theorem row_baseline (i : Fin slots) :
    total (fun j => indicator (i ≠ j) 1) = slots - 1 := by
  have h : ∀ j : Fin slots, indicator (i ≠ j) 1 + indicator (j = i) 1 = 1 := by
    intro j
    by_cases he : j = i
    · subst j
      simp [indicator]
    · simp [indicator, he, Ne.symm he]
  have ht := congrArg total (funext h)
  rw [total_add, total_single, total_const] at ht
  omega

private theorem row_accepts (C : ConflictGraph v) (p q : Strategy slots v) (i : Fin slots) :
    total (fun j => if GameAccepts C p q i j then 1 else 0) +
      total (fun j => indicator (i ≠ j ∧ LabelsConflict C (p i) (q j) = true) 1) =
      (slots - 1) + (if LabelsAgree (p i) (q i) then 1 else 0) := by
  let diag (j : Fin slots) := indicator (j = i) (if LabelsAgree (p i) (q i) then 1 else 0)
  rw [← row_baseline i, ← total_single i (if LabelsAgree (p i) (q i) then 1 else 0)]
  rw [← total_add, ← total_add]
  apply congrArg total
  funext j
  by_cases he : i = j
  · subst j
    simp [GameAccepts, indicator]
  · cases h : LabelsConflict C (p i) (q j) <;> simp [GameAccepts, indicator, he, Ne.symm he, h]

private theorem accept_identity (C : ConflictGraph v) (p q : Strategy slots v) :
    acceptCount C p q + offDiagonalRejections C p q = slots * (slots - 1) + diagonal p q := by
  have h := congrArg total (funext (row_accepts C p q))
  rw [total_add, total_add, total_const] at h
  exact h

private noncomputable def cleaned (C : ConflictGraph v) (p q : Strategy slots v) :
    Strategy slots v :=
  letI := Classical.propDecidable
  fun i =>
    if LabelsAgree (p i) (q i) = true ∧
        (∀ j, i ≠ j → LabelsAgree (p j) (q j) = true → LabelsConflict C (p i) (p j) = false)
    then p i else none

private theorem cleaned_independent (C : ConflictGraph v) (p q : Strategy slots v) :
    IndependentStrategy C (cleaned C p q) := by
  intro i j hij
  unfold cleaned
  split
  next hi =>
    split
    next hj => exact hi.2 j hij hj.1
    next => exact conflict_none_right C (p i)
  next =>
    cases (cleaned C p q) j <;> rfl

private theorem cleaned_count (C : ConflictGraph v) (p q : Strategy slots v) :
    diagonal p q ≤ activeCount (cleaned C p q) + offDiagonalRejections C p q := by
  unfold diagonal activeCount offDiagonalRejections
  rw [← total_add]
  apply total_le
  intro i
  by_cases hg : LabelsAgree (p i) (q i) = true
  · simp only [hg, ite_true]
    unfold cleaned
    split
    next =>
      rw [(agree_active hg).2]
      simp
    next ho =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.zero_add]
      have hnot : ¬ ∀ j, i ≠ j → LabelsAgree (p j) (q j) = true →
          LabelsConflict C (p i) (p j) = false := fun h => ho ⟨hg, h⟩
      have hbad : ∃ j, i ≠ j ∧ LabelsConflict C (p i) (q j) = true := by
        apply Classical.byContradiction
        intro hn
        apply hnot
        intro j hj hg'
        cases hconf : LabelsConflict C (p i) (p j)
        · rfl
        · rw [(agree_active hg').1] at hconf
          exact False.elim (hn ⟨j, hj, hconf⟩)
      obtain ⟨j, hj⟩ := hbad
      have ht := term_le_total
        (fun j => indicator (i ≠ j ∧ LabelsConflict C (p i) (q j) = true) 1) j
      simpa [indicator_true hj] using ht
  · cases he : LabelsAgree (p i) (q i)
    · simp
    · exact False.elim (hg he)

private theorem independent_failures_zero {p : Strategy slots v} (hp : IndependentStrategy C p) :
    offDiagonalRejections C p p = 0 := by
  have hr (i : Fin slots) :
      (fun j => indicator (i ≠ j ∧ LabelsConflict C (p i) (p j) = true) 1) = fun _ => 0 := by
    funext j
    exact indicator_false fun ⟨hne, hc⟩ => Bool.noConfusion ((hp i j hne).symm.trans hc)
  simp [offDiagonalRejections, hr, total_zero]

theorem exact_slot_game {k : Nat} (h : IsSlotIndependentNumber C slots k) :
    (∃ p q : Strategy slots v, acceptCount C p q = slots * (slots - 1) + k) ∧
    ∀ p q : Strategy slots v, acceptCount C p q ≤ slots * (slots - 1) + k := by
  obtain ⟨⟨p, hp, hk⟩, hmax⟩ := h
  constructor
  · refine ⟨p, p, ?_⟩
    have h := accept_identity C p p
    have he : diagonal p p = activeCount p := by simp [diagonal, activeCount, self_agree]
    simpa [independent_failures_zero hp, he, hk] using h
  · intro p q
    have h₁ := accept_identity C p q
    have h₂ := cleaned_count C p q
    have h₃ := hmax (cleaned C p q) (cleaned_independent C p q)
    omega

private theorem active_length (p : Strategy slots v) :
    ((List.finRange slots).filterMap p).length = activeCount p := by
  unfold activeCount total
  generalize List.finRange slots = l
  induction l with
  | nil => rfl
  | cons i l ih => cases hp : p i <;> simp [hp, ih, Nat.add_comm]

private theorem active_upper (p : Strategy slots v) : activeCount p ≤ slots := by
  rw [← active_length]
  simpa using List.length_filterMap_le p (List.finRange slots)

private theorem active_pairwise {p : Strategy slots v} (hp : IndependentStrategy C p) :
    ((List.finRange slots).filterMap p).Pairwise (fun a b => a ≠ b ∧ C a b = false) := by
  apply List.pairwise_filterMap.mpr
  apply (List.nodup_finRange slots).imp
  intro i j hij a hai b hbj
  have h := hp i j hij
  simpa [hai, hbj, LabelsConflict] using h

private def listStrategy (xs : List (Fin v)) : Strategy slots v :=
  fun i => xs[i.val]?

private theorem list_strategy_independent (hs : ∀ a b, C a b = C b a)
    {xs : List (Fin v)} (hl : xs.Pairwise (fun a b => a ≠ b ∧ C a b = false)) :
    IndependentStrategy C (listStrategy (slots := slots) xs) := by
  intro i j hij
  change LabelsConflict C xs[i.val]? xs[j.val]? = false
  by_cases hi : i.val < xs.length
  · by_cases hj : j.val < xs.length
    · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      by_cases hlt : i.val < j.val
      · obtain ⟨hd, hc⟩ := hl.rel_getElem_of_lt hi hj hlt
        simp [LabelsConflict, hd, hc]
      · have hgt : j.val < i.val := by omega
        obtain ⟨hd, hc⟩ := hl.rel_getElem_of_lt hj hi hgt
        simp [LabelsConflict, Ne.symm hd, hs xs[i.val] xs[j.val], hc]
    · rw [List.getElem?_eq_none (show xs.length ≤ j.val by omega)]
      exact conflict_none_right C _
  · rw [List.getElem?_eq_none (show xs.length ≤ i.val by omega)]
    rfl

private theorem list_strategy_count (xs : List (Fin v)) :
    activeCount (listStrategy (slots := slots) xs) = min slots xs.length := by
  have h : (fun i : Fin slots => if (listStrategy xs i).isSome then 1 else 0) =
      fun i => if i.val < xs.length then 1 else 0 := by
    funext i
    by_cases hi : i.val < xs.length
    · simp [listStrategy, hi]
    · simp [listStrategy, hi]
  unfold activeCount
  rw [h, total_initial, Nat.mul_one]

theorem exact_reverse_game {k : Nat} (hs : ∀ a b, C a b = C b a)
    (hk : IsGraphIndependenceNumber C k) :
    (∃ p q : Strategy slots v, acceptCount C p q = slots * (slots - 1) + min slots k) ∧
    ∀ p q : Strategy slots v, acceptCount C p q ≤ slots * (slots - 1) + min slots k := by
  apply exact_slot_game
  obtain ⟨⟨xs, hl, hp⟩, hmax⟩ := hk
  refine ⟨⟨listStrategy xs, list_strategy_independent hs hp, ?_⟩, ?_⟩
  · rw [list_strategy_count, hl]
  · intro p hp
    exact Nat.le_min.mpr ⟨active_upper p,
      active_length p ▸ hmax _ (active_pairwise hp)⟩

private theorem conflict_symm (hs : ∀ a b, C a b = C b a) (a b : Option (Fin v)) :
    LabelsConflict C a b = LabelsConflict C b a := by
  cases a <;> cases b <;> simp [LabelsConflict, hs, BEq.comm]

private def retain (C : ConflictGraph v) (p q : Strategy slots v) (i : Fin slots) : Prop :=
  LabelsAgree (p i) (q i) = true ∧
    ∀ j, j < i → LabelsAgree (p j) (q j) = true → LabelsConflict C (p i) (p j) = false

private noncomputable def repaired (C : ConflictGraph v) (p q : Strategy slots v) :
    Strategy slots v :=
  letI := Classical.propDecidable
  fun i => if retain C p q i then p i else none

private theorem repaired_independent (hs : ∀ a b, C a b = C b a) (p q : Strategy slots v) :
    IndependentStrategy C (repaired C p q) := by
  intro i j hne
  unfold repaired
  split
  next hi =>
    split
    next hj =>
      by_cases hlt : j < i
      · exact hi.2 j hlt hj.1
      · rw [conflict_symm hs]
        exact hj.2 i (by omega) hi.1
    next => exact conflict_none_right C _
  next => cases repaired C p q j <;> rfl

private theorem rejected_of_dropped (C : ConflictGraph v) (p q : Strategy slots v) (i : Fin slots)
    (hg : LabelsAgree (p i) (q i) = true) (hd : ¬ retain C p q i) :
    ∃ j, j < i ∧ LabelsAgree (p j) (q j) = true ∧ LabelsConflict C (p i) (p j) = true := by
  apply Classical.byContradiction
  intro hn
  apply hd
  refine ⟨hg, fun j hj hg' => ?_⟩
  cases hc : LabelsConflict C (p i) (p j)
  · rfl
  · exact (hn ⟨j, hj, hg', hc⟩).elim

private theorem repair_charge (C : ConflictGraph v) (p q : Strategy slots v)
    (charge : Fin slots → Fin slots → Nat)
    (hcharge : ∀ i j, j < i → LabelsAgree (p i) (q i) = true →
      LabelsAgree (p j) (q j) = true → LabelsConflict C (p i) (p j) = true → 1 ≤ charge i j) :
    diagonal p q ≤ activeCount (repaired C p q) + total (fun i => total (charge i)) := by
  unfold diagonal activeCount
  rw [← total_add]
  apply total_le
  intro i
  by_cases hg : LabelsAgree (p i) (q i) = true
  · by_cases hr : retain C p q i
    · simp [hg, repaired, hr, (agree_active hg).2]
    · obtain ⟨j, hj, hg', hc⟩ := rejected_of_dropped C p q i hg hr
      have ht := Nat.le_trans (hcharge i j hj hg hg' hc) (term_le_total (charge i) j)
      simpa [repaired, hg, hr] using ht
  · cases hb : LabelsAgree (p i) (q i)
    · simp
    · exact (hg hb).elim

private theorem repair_edge_bound (hs : ∀ a b, C a b = C b a) (p q : Strategy slots v) :
    2 * diagonal p q ≤ 2 * activeCount (repaired C p q) + offDiagonalRejections C p q := by
  let row (i j : Fin slots) := indicator (j < i ∧ LabelsConflict C (p i) (q j) = true) 1
  let col (i j : Fin slots) := indicator (j < i ∧ LabelsConflict C (p j) (q i) = true) 1
  have hr := repair_charge C p q row (fun i j hj _ hq hc => by
    have ht : LabelsConflict C (p i) (q j) = true := (agree_active hq).1 ▸ hc
    rw [show row i j = 1 from indicator_true ⟨hj, ht⟩]
    exact Nat.le_refl _)
  have hc := repair_charge C p q col (fun i j hj hq _ hp => by
    have ht : LabelsConflict C (p j) (q i) = true := by
      rw [← (agree_active hq).1, conflict_symm hs]
      exact hp
    rw [show col i j = 1 from indicator_true ⟨hj, ht⟩]
    exact Nat.le_refl _)
  have hf : offDiagonalRejections C p q =
      total (fun i => total (row i)) + total (fun i => total (col i)) := by
    rw [total_swap col, ← total_add]
    apply congrArg total
    funext i
    rw [← total_add]
    apply congrArg total
    funext j
    by_cases h₀ : i = j
    · subst j
      simp [indicator, row, col]
    · by_cases h₁ : i < j
      · have h₂ : ¬ j < i := by omega
        simp [indicator, row, col, h₀, h₁, h₂]
      · have h₂ : j < i := by omega
        simp [indicator, row, col, h₀, h₁, h₂]
  omega

theorem reverse_game_repair {k : Nat} (hs : ∀ a b, C a b = C b a)
    (hk : IsGraphIndependenceNumber C k) (p q : Strategy slots v) :
    let deficit := slots * (slots - 1) + min slots k - acceptCount C p q
    offDiagonalRejections C p q ≤ 2 * deficit ∧
      ∃ s : Strategy slots v, IndependentStrategy C s ∧ min slots k - deficit ≤ activeCount s := by
  have hupper := (exact_reverse_game hs hk).2 p q
  have hbalance := accept_identity C p q
  have hrepair := repair_edge_bound hs p q
  have hind := repaired_independent hs p q
  have hcap : activeCount (repaired C p q) ≤ min slots k := by
    exact Nat.le_min.mpr ⟨active_upper _, active_length _ ▸ hk.2 _ (active_pairwise hind)⟩
  refine ⟨by omega, repaired C p q, hind, ?_⟩
  omega

end NPOracle
