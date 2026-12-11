import Theoretical.Hierarchy.Advice.ParityIsolationBatch

namespace NPOracle.ParityIsolation

private theorem coordinate_event_count {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
    [∀ i, Fintype (A i)] (i : I) (P : A i → Prop) :
    eventCount ((j : I) → A j) (fun t => P (t i)) =
      eventCount (A i) P * Fintype.card ((j : {j : I // j ≠ i}) → A j.val) := by
  classical
  let e := Equiv.piSplitAt i A
  let f : {t : (j : I) → A j // P (t i)} ≃ {x // P x} × ((j : {j : I // j ≠ i}) → A j.val) :=
    { toFun := fun t => (⟨(e t.val).1, t.property⟩, (e t.val).2)
      invFun := fun v => ⟨e.symm (v.1.val, v.2), by
        change P ((e (e.symm (v.1.val, v.2))).1)
        rw [e.apply_symm_apply]
        exact v.1.property⟩
      left_inv := fun t => Subtype.ext (e.symm_apply_apply t.val)
      right_inv := fun v => by
        apply Prod.ext
        · exact Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (v.1.val, v.2)))
        · change (e (e.symm (v.1.val, v.2))).2 = v.2
          rw [e.apply_symm_apply] }
  rw [eventCount_card, eventCount_card, Nat.card_congr f, Nat.card_prod, Nat.card_eq_fintype_card (α := (j : {j : I // j ≠ i}) → A j.val)]

private theorem finite_complement {A : Type} [Fintype A] (P : A → Prop) :
    eventCount A P + eventCount A (fun a => ¬P a) = Fintype.card A := by
  classical
  let yes := @Finset.filter A P (fun _ => Classical.propDecidable _) Finset.univ
  let no := @Finset.filter A (fun a => ¬P a) (fun _ => Classical.propDecidable _) Finset.univ
  have dis : Disjoint yes no := Finset.disjoint_left.mpr (by
    intro a hy hn
    have hn' : ¬P a := by simpa only [no, Finset.mem_filter, Finset.mem_univ, true_and] using hn
    exact hn' (Finset.mem_filter.mp hy).2)
  have cover : yes ∪ no = Finset.univ := by ext a; simp [yes, no, Classical.em]
  change yes.card + no.card = _
  rw [← Finset.card_union_of_disjoint dis, cover, Finset.card_univ]

private theorem all_draws_event {A : Type} [Fintype A] (P : A → Prop) (draws : Nat) :
    eventCount (Fin draws → A) (fun t => ∀ i, P (t i)) = eventCount A P ^ draws := by
  let e : {t : Fin draws → A // ∀ i, P (t i)} ≃ (Fin draws → {x : A // P x}) :=
    { toFun := fun t i => ⟨t.val i, t.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- The fixed batch isolates an actual singleton bucket. This is stronger
than an odd-count statement and is independent of a modulus used to read
the unique survivor. -/
theorem fixed_batch_isolates_singleton {n : Nat} (witnesses : Finset (Vector n)) (hw : witnesses.Nonempty) :
    3 * eventCount (BatchTape n) (fun t => ¬∃ copy width, (survivors witnesses (t copy width)).card = 1) ≤
      Fintype.card (BatchTape n) := by
  classical
  obtain ⟨k, hk, hgood⟩ := exists_isolation_width witnesses hw
  let i : Fin (n + 3) := ⟨k, by omega⟩
  let P (t : WidthTape n) := ∃ width, (survivors witnesses (t width)).card = 1
  let phase (t : Tape n k) := (survivors witnesses t).card = 1
  let rest := (j : {j : Fin (n + 3) // j ≠ i}) → Tape n j.val.val
  have hc : Fintype.card (WidthTape n) = Fintype.card (Tape n k) * Fintype.card rest :=
    (Fintype.card_congr (Equiv.piSplitAt i (fun j => Tape n j.val))).trans (Fintype.card_prod _ _)
  have hcount : eventCount (WidthTape n) (fun t => phase (t i)) = eventCount (Tape n k) phase * Fintype.card rest :=
    coordinate_event_count (A := fun j : Fin (n + 3) => Tape n j.val) i phase
  have hphase : Fintype.card (WidthTape n) ≤ 8 * eventCount (WidthTape n) P := by
    rw [hc]
    calc
      _ ≤ (8 * eventCount (Tape n k) phase) * Fintype.card rest := Nat.mul_le_mul_right _ hgood
      _ = 8 * eventCount (WidthTape n) (fun t => phase (t i)) := by rw [hcount, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (eventCount_mono (fun t h => ⟨i, h⟩))
  let bad := eventCount (WidthTape n) (fun t => ¬P t)
  let total := Fintype.card (WidthTape n)
  have hbad : 8 * bad ≤ 7 * total := by
    have hb := finite_complement P
    change eventCount (WidthTape n) P + bad = total at hb
    change total ≤ 8 * eventCount (WidthTape n) P at hphase
    omega
  have heil : (fun t : BatchTape n => ¬∃ copy width, (survivors witnesses (t copy width)).card = 1) = (fun t => ∀ copy, ¬P (t copy)) :=
    funext fun t => propext not_exists
  rw [heil, all_draws_event (fun t => ¬P t) 9, Fintype.card_fun, Fintype.card_fin]
  change 3 * bad ^ 9 ≤ total ^ 9
  have hmul := Nat.pow_le_pow_left hbad 9
  rw [mul_pow, mul_pow] at hmul
  refine Nat.le_of_mul_le_mul_left (c := 8 ^ 9) ?_ (by decide)
  calc
    _ = 3 * (8 ^ 9 * bad ^ 9) := by ac_rfl
    _ ≤ 3 * (7 ^ 9 * total ^ 9) := Nat.mul_le_mul_left _ hmul
    _ = (3 * 7 ^ 9) * total ^ 9 := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end NPOracle.ParityIsolation
