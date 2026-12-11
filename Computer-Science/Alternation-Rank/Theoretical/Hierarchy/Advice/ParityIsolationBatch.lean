import Theoretical.Hierarchy.Advice.ParityIsolationBatchModel
import Theoretical.Hierarchy.Advice.ParityIsolationCircuit

namespace NPOracle.ParityIsolation

open BinaryResidue

private theorem pi_coordinate_count {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (i : I) (P : A i → Prop) :
    eventCount ((j : I) → A j) (fun tape => P (tape i)) =
      eventCount (A i) P * Fintype.card ((j : {j : I // j ≠ i}) → A j.val) := by
  classical
  let e := Equiv.piSplitAt i A
  let rest := (j : {j : I // j ≠ i}) → A j.val
  let f : {tape : (j : I) → A j // P (tape i)} ≃ {value : A i // P value} × rest :=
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
  rw [eventCount_card, eventCount_card, Nat.card_congr f, Nat.card_prod, Nat.card_eq_fintype_card (α := rest)]

private theorem count_all_independent {Ω : Type} [Fintype Ω] (N : Nat) (P : Ω → Prop) :
    eventCount (Fin N → Ω) (fun tapes => ∀ i, P (tapes i)) = eventCount Ω P ^ N := by
  classical
  let e : {tapes : Fin N → Ω // ∀ i, P (tapes i)} ≃ (Fin N → {tape : Ω // P tape}) :=
    { toFun := fun tapes i => ⟨tapes.val i, tapes.property i⟩
      invFun := fun t => ⟨fun i => (t i).val, fun i => (t i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin]

private theorem width_yes_count {n : Nat} (circuit : BooleanCircuit n) (hsat : ∃ x : Transcript n, circuit.eval x = true) :
    Fintype.card (WidthTape n) ≤ 8 * eventCount (WidthTape n) (fun t => widthOutput circuit wordCircuitParity t = true) := by
  obtain ⟨k, hk, hprob⟩ := (one_sided_raw_isolation circuit).1 hsat
  let i : Fin (n + 3) := ⟨k, by omega⟩
  let P (t : Tape n k) := wordCircuitParity (isolationQuery circuit t) = true
  let rest := (j : {j : Fin (n + 3) // j ≠ i}) → Tape n j.val.val
  have hcard : Fintype.card (WidthTape n) = Fintype.card (Tape n k) * Fintype.card rest :=
    (Fintype.card_congr (Equiv.piSplitAt i (fun j => Tape n j.val))).trans (Fintype.card_prod _ _)
  have hhit : ∀ t : WidthTape n, P (t i) → widthOutput circuit wordCircuitParity t = true := by
    intro t ht
    simp only [widthOutput, widthQueries, List.any_eq_true, List.mem_ofFn]
    exact ⟨_, ⟨i, rfl⟩, ht⟩
  have hcount : eventCount (WidthTape n) (fun t => P (t i)) = eventCount (Tape n k) P * Fintype.card rest :=
    pi_coordinate_count (A := fun j : Fin (n + 3) => Tape n j.val) i P
  rw [hcard]
  calc
    _ ≤ (8 * eventCount (Tape n k) P) * Fintype.card rest := Nat.mul_le_mul_right _ hprob
    _ = 8 * eventCount (WidthTape n) (fun t => P (t i)) := by rw [hcount, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (eventCount_mono hhit)

private theorem split_bool_count {Ω : Type} [Fintype Ω] (f : Ω → Bool) :
    eventCount Ω (fun t => f t = true) + eventCount Ω (fun t => f t = false) = Fintype.card Ω := by
  classical
  let ys : Finset Ω := @Finset.filter Ω (fun t => f t = true) (fun _ => Classical.propDecidable _) Finset.univ
  let ns : Finset Ω := @Finset.filter Ω (fun t => f t = false) (fun _ => Classical.propDecidable _) Finset.univ
  have hd : Disjoint ys ns := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hy : f a = true := by simpa only [ys, Finset.mem_filter, Finset.mem_univ, true_and] using ha
    have hn : f a = false := by simpa only [ns, Finset.mem_filter, Finset.mem_univ, true_and] using hb
    simp [hy] at hn
  have hu : ys ∪ ns = Finset.univ := by
    ext a
    simp only [ys, ns, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f a <;> simp
  change ys.card + ns.card = _
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]

private theorem batch_yes_iff {n : Nat} (circuit : BooleanCircuit n) (oracle : List Bool → Bool) (tape : BatchTape n) :
    batchOutput circuit oracle tape = true ↔ ∃ j, widthOutput circuit oracle (tape j) = true := by
  simp only [batchOutput, batchQueries, List.any_eq_true, List.mem_flatMap, List.mem_ofFn, widthOutput]
  constructor
  · rintro ⟨w, ⟨t, ⟨j, rfl⟩, hw⟩, ha⟩
    exact ⟨j, w, hw, ha⟩
  · rintro ⟨j, w, hw, ha⟩
    exact ⟨w, ⟨tape j, ⟨j, rfl⟩, hw⟩, ha⟩

private theorem batch_no_iff {n : Nat} (circuit : BooleanCircuit n) (oracle : List Bool → Bool) (tape : BatchTape n) :
    batchOutput circuit oracle tape = false ↔ ∀ j, widthOutput circuit oracle (tape j) = false := by
  rw [← Bool.not_eq_true, batch_yes_iff, not_exists]
  simp only [Bool.not_eq_true]

/-- This is one fixed batch of genuine raw parity queries. On a satisfiable
input its false-negative probability is at most one third, while on an
unsatisfiable input no tape produces a false positive. -/
theorem randomized_raw_batch_isolation {n : Nat} (circuit : BooleanCircuit n) :
    ((∃ x : Transcript n, circuit.eval x = true) →
      3 * eventCount (BatchTape n) (fun tape => batchOutput circuit wordCircuitParity tape = false) ≤
        Fintype.card (BatchTape n)) ∧
    ((∀ x : Transcript n, circuit.eval x = false) → ∀ tape : BatchTape n,
      batchOutput circuit wordCircuitParity tape = false) := by
  refine ⟨?_, ?_⟩
  · intro hsat
    let m := Fintype.card (WidthTape n)
    let bad := eventCount (WidthTape n) (fun t => widthOutput circuit wordCircuitParity t = false)
    have hp := width_yes_count circuit hsat
    have hs := split_bool_count (widthOutput circuit wordCircuitParity)
    have hbound : 8 * bad ≤ 7 * m := by dsimp only [bad, m]; omega
    have hcount : eventCount (BatchTape n) (fun tape => batchOutput circuit wordCircuitParity tape = false) = bad ^ 9 := by
      simp_rw [batch_no_iff]
      exact count_all_independent (Ω := WidthTape n) 9 (fun t => widthOutput circuit wordCircuitParity t = false)
    rw [hcount, Fintype.card_fun, Fintype.card_fin]
    change 3 * bad ^ 9 ≤ m ^ 9
    have hb := Nat.pow_le_pow_left hbound 9
    rw [mul_pow, mul_pow] at hb
    refine Nat.le_of_mul_le_mul_left (c := 8 ^ 9) ?_ (by decide)
    calc
      8 ^ 9 * (3 * bad ^ 9) = 3 * (8 ^ 9 * bad ^ 9) := by ac_rfl
      _ ≤ 3 * (7 ^ 9 * m ^ 9) := Nat.mul_le_mul_left _ hb
      _ = (3 * 7 ^ 9) * m ^ 9 := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · intro hno tape
    rw [batch_no_iff]
    intro j
    have zero (k : Fin (n + 3)) := (one_sided_raw_isolation circuit).2 hno k.val (tape j k)
    rw [← Bool.not_eq_true]
    simp only [widthOutput, widthQueries, List.any_eq_true, List.mem_ofFn]
    rintro ⟨_, ⟨k, rfl⟩, h⟩
    rw [zero k] at h
    cases h

end NPOracle.ParityIsolation
