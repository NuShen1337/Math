import Theoretical.Hierarchy.Toda.TodaCountBitsModel
import Theoretical.Hierarchy.Toda.TodaCountWitness

namespace NPOracle.TodaCountLift

private def splitEquiv (m : Nat) : Transcript (3 + 4 * m) ≃ Transcript 3 × (Fin 4 → Transcript m) where
  toFun := splitTags
  invFun := joinTags
  left_inv bits := by
    funext i
    obtain ⟨j | j, rfl⟩ := (finSumFinEquiv (m := 3) (n := 4 * m)).surjective i
    · simp only [splitTags, joinTags, Equiv.symm_apply_apply]
    · obtain ⟨⟨k, l⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := m)).surjective j
      simp only [splitTags, joinTags, Equiv.symm_apply_apply]
  right_inv parts := by
    apply Prod.ext
    · funext i
      simp only [splitTags, joinTags, Equiv.symm_apply_apply]
    · funext i j
      simp only [splitTags, joinTags, Equiv.symm_apply_apply]

private theorem reindex_count {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → Prop) :
    eventCount A (fun a => p (e a)) = eventCount B p := by
  let f : {a : A // p (e a)} ≃ {b : B // p b} :=
    { toFun := fun a => ⟨e a.val, a.property⟩
      invFun := fun b => ⟨e.symm b.val, by rw [e.apply_symm_apply]; exact b.property⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val) }
  rw [eventCount_card, eventCount_card, Nat.card_congr f]

private theorem indicator_event {A : Type} [Fintype A] (p : A → Prop) :
    (∑ x : A, indicator (p x) (1 : Nat)) = eventCount A p := by
  classical
  unfold eventCount indicator
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem all_blocks_count {A : Type} [Fintype A] (verify : A → Bool) (r : Nat) :
    eventCount (Fin r → A) (fun w => (List.ofFn w).all verify = true) = eventCount A (fun w => verify w = true) ^ r := by
  let e : {w : Fin r → A // (List.ofFn w).all verify = true} ≃ (Fin r → {x : A // verify x = true}) :=
    { toFun := fun w i => ⟨w.val i, List.all_eq_true.mp w.property _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
      invFun := fun f => ⟨fun i => (f i).val, List.all_eq_true.mpr (by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin]

private theorem zero_block {m : Nat} (x : Transcript m) : ((List.ofFn x).all (!·) = true) ↔ x = fun _ => false := by
  rw [List.all_eq_true, List.forall_mem_ofFn_iff, funext_iff]
  exact forall_congr' fun i => by cases x i <;> decide

private theorem cubic_blocks_count {m : Nat} (verify : Transcript m → Bool) :
    eventCount (Fin 4 → Transcript m) (fun w =>
      ((List.ofFn fun i : Fin 3 => w i.castSucc).all verify && (List.ofFn (w (Fin.last 3))).all (!·)) = true) =
      eventCount (Transcript m) (fun x => verify x = true) ^ 3 := by
  let good (w : Fin 4 → Transcript m) :=
    ((List.ofFn fun i : Fin 3 => w i.castSucc).all verify && (List.ofFn (w (Fin.last 3))).all (!·)) = true
  let e : {w : Fin 4 → Transcript m // good w} ≃ {w : Fin 3 → Transcript m // (List.ofFn w).all verify = true} :=
    { toFun := fun w => ⟨fun j => w.val j.castSucc, (Bool.and_eq_true_iff.mp w.property).1⟩
      invFun := fun w => ⟨Fin.snoc (α := fun _ => Transcript m) w.val (fun _ => false), by
        refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
        · simpa only [Fin.snoc_castSucc] using w.property
        · rw [Fin.snoc_last, zero_block]⟩
      left_inv := fun w => Subtype.ext (by
        funext j
        change Fin.snoc (α := fun _ => Transcript m) (fun i => w.val i.castSucc) (fun _ => false) j = w.val j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]
          exact ((zero_block _).mp (Bool.and_eq_true_iff.mp w.property).2).symm
        · rw [Fin.snoc_castSucc])
      right_inv := fun w => Subtype.ext (by
        funext i
        change Fin.snoc (α := fun _ => Transcript m) w.val (fun _ => false) i.castSucc = w.val i
        rw [Fin.snoc_castSucc]) }
  change eventCount _ good = _
  rw [eventCount_card, Nat.card_congr e, ← eventCount_card, all_blocks_count]

private theorem tag_counts (a b : Nat) :
    (∑ flags : Transcript 3, if flags 0 then (if flags 1 && flags 2 then 0 else b) else a) = 4 * a + 3 * b := by
  classical
  have he (n : Nat) (v : (Fin (n + 1) → Bool) → Nat) :
      (∑ f, v f) = ∑ rest : Fin n → Bool, (v (Fin.cons false rest) + v (Fin.cons true rest)) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_bool, Nat.add_comm]
    rfl
  rw [he 2]
  simp only [Fin.cons_zero, Bool.false_eq_true, ite_false, ite_true]
  change (∑ f : Fin 2 → Bool, (a + (if f 0 && f 1 then 0 else b))) = _
  rw [he 1]
  simp only [Fin.cons_zero, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false]
  change (∑ f : Fin 1 → Bool, ((a + b) + (a + (if f 0 then 0 else b)))) = _
  rw [he 0]
  simp only [Fin.cons_zero, Bool.false_eq_true, ite_false, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have card : Fintype.card (Fin 0 → Bool) = 1 := by simp
  rw [card]
  change 1 * (a + b + (a + b) + (a + b + (a + 0))) = 4 * a + 3 * b
  omega

private theorem branch_count {m : Nat} (verify : Transcript m → Bool) :
    eventCount (Transcript 3 × (Fin 4 → Transcript m)) (fun data => branchCheck verify data.1 data.2 = true) =
      lift (eventCount (Transcript m) (fun bits => verify bits = true)) := by
  classical
  rw [← indicator_event, Fintype.sum_prod_type]
  let a := eventCount (Transcript m) (fun x => verify x = true)
  have perTag (tag : Transcript 3) :
      (∑ batch, indicator (branchCheck verify tag batch = true) (1 : Nat)) =
        if tag 0 then (if tag 1 && tag 2 then 0 else a ^ 4) else a ^ 3 := by
    unfold branchCheck
    by_cases h : tag 0 = true
    · simp only [h, ite_true]
      cases ht : (tag 1 && tag 2)
      · simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, indicator_event, all_blocks_count, a]
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, indicator, ite_false, Finset.sum_const_zero, ite_true]
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [indicator_event, cubic_blocks_count]
  simp_rw [perTag]
  exact tag_counts _ _

/-- The bit-level verifier realizes the positive polynomial with exactly
the branch-tree count, even when the base witness occupies zero bits. -/
theorem reserved_count {leaf : Nat} (verify : Transcript leaf → Bool) (levels : Nat) :
    eventCount (Transcript (reservedBits leaf levels)) (fun bits => checkReserved verify levels bits = true) =
      iterateLift levels (eventCount (Transcript leaf) (fun x => verify x = true)) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
    let p (data : Transcript 3 × (Fin 4 → Transcript (reservedBits leaf levels))) :=
      branchCheck (checkReserved verify levels) data.1 data.2 = true
    change eventCount (Transcript (3 + 4 * reservedBits leaf levels)) (fun bits => p (splitEquiv (reservedBits leaf levels) bits)) = _
    rw [reindex_count (splitEquiv (reservedBits leaf levels)) p]
    rw [show eventCount _ p = _ from branch_count (checkReserved verify levels), ih]
    rfl

theorem recover_count_with_boolean_witnesses {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool) :
    let levels := Nat.log 2 outer + 1
    decode (2 ^ (2 ^ levels)) (eventCount (Transcript outer × Transcript (reservedBits leaf levels))
      (fun bits => outerCheckReserved levels verify bits = true)) =
      eventCount (Transcript outer) (fun x => eventCount (Transcript leaf) (fun w => verify x w = true) % 2 = 1) := by
  dsimp only
  have h (t : Nat) : eventCount (Transcript outer × Transcript (reservedBits leaf t))
        (fun bits => outerCheckReserved t verify bits = true) =
      ∑ x, iterateLift t (eventCount (Transcript leaf) (fun w => verify x w = true)) := by
    rw [← indicator_event, Fintype.sum_prod_type]
    simp only [outerCheckReserved, indicator_event, reserved_count]
  rw [h, recover_odd_count_on_bits]

end NPOracle.TodaCountLift
