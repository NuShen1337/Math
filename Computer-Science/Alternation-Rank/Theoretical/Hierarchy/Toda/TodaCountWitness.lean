import Theoretical.Hierarchy.Toda.TodaCountWitnessModel
import Theoretical.Hierarchy.Toda.TodaCountLift
import Mathlib.Data.Fintype.Sum

namespace NPOracle.TodaCountLift

private theorem block_count {A : Type} [Fintype A] (d : Nat) (p : A → Bool) :
    eventCount (Fin d → A) (fun w => (List.ofFn w).all p = true) = eventCount A (fun w => p w = true) ^ d := by
  let e : {w : Fin d → A // (List.ofFn w).all p = true} ≃ (Fin d → {x : A // p x = true}) :=
    { toFun := fun w i => ⟨w.val i, (List.all_eq_true.mp w.property) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
      invFun := fun f => ⟨fun i => (f i).val, List.all_eq_true.mpr (by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin]

private theorem tag_count {A : Type} [Fintype A] (tags : Nat) (p : A → Prop) :
    eventCount (Fin tags × A) (fun x => p x.2) = tags * eventCount A p := by
  let e : {x : Fin tags × A // p x.2} ≃ Fin tags × {w : A // p w} :=
    { toFun := fun x => (x.val.1, ⟨x.val.2, x.property⟩)
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_prod, Nat.card_fin]

private theorem sum_count {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop) :
    eventCount (A ⊕ B) (Sum.elim p q) = eventCount A p + eventCount B q := by
  let e : {x : A ⊕ B // Sum.elim p q x} ≃ {a : A // p a} ⊕ {b : B // q b} :=
    { toFun := fun x => match x with
      | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
      | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
      invFun := fun
        | .inl a => ⟨.inl a.val, a.property⟩
        | .inr b => ⟨.inr b.val, b.property⟩
      left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [eventCount_card, eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_sum]

/-- The positive count lift is itself an exact count of an explicit witness
relation. The original acceptance predicate is reused at the leaves. -/
theorem lifted_witness_count {base : Type} [Fintype base] (verify : base → Bool) (levels : Nat) :
    eventCount (Witness base levels) (fun proof => check verify levels proof = true) =
      iterateLift levels (eventCount base (fun w => verify w = true)) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
    let p (branch : Fin 4 × (Fin 3 → Witness base levels)) := (List.ofFn branch.2).all (check verify levels) = true
    let q (branch : Fin 3 × (Fin 4 → Witness base levels)) := (List.ofFn branch.2).all (check verify levels) = true
    have h : (fun proof : Witness base (levels + 1) => check verify (levels + 1) proof = true) = Sum.elim p q := by
      funext proof
      cases proof <;> rfl
    rw [h]
    change eventCount ((Fin 4 × (Fin 3 → Witness base levels)) ⊕ (Fin 3 × (Fin 4 → Witness base levels))) (Sum.elim p q) = _
    rw [sum_count]
    unfold p q
    rw [tag_count 4 (fun w : Fin 3 → Witness base levels => (List.ofFn w).all (check verify levels) = true),
      tag_count 3 (fun w : Fin 4 → Witness base levels => (List.ofFn w).all (check verify levels) = true),
      block_count, block_count, ih]
    rfl

private theorem indicator_count {A : Type} [Fintype A] (P : A → Prop) :
    (∑ a : A, indicator (P a) (1 : Nat)) = eventCount A P := by
  classical
  unfold eventCount indicator
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem lifted_outer_witness_count {Outer base : Type} [Fintype Outer] [Fintype base]
    (verify : Outer → base → Bool) (levels : Nat) :
    eventCount (Outer × Witness base levels) (fun proof => outerCheck levels verify proof = true) =
      ∑ x, iterateLift levels (eventCount base (fun w => verify x w = true)) := by
  rw [← indicator_count, Fintype.sum_prod_type]
  simp only [outerCheck, indicator_count, lifted_witness_count]

theorem used_bits_le {base : Type} (leafBits : base → Nat) (baseWidth : Nat) (h : ∀ b, leafBits b ≤ baseWidth)
    (levels : Nat) (proof : Witness base levels) : usedBits leafBits levels proof ≤ reservedBits baseWidth levels := by
  induction levels with
  | zero => exact h proof
  | succ levels ih =>
    cases proof with
    | inl branch =>
      have ht : ∑ i : Fin 3, usedBits leafBits levels (branch.2 i) ≤ 3 * reservedBits baseWidth levels :=
        (Finset.sum_le_sum fun i _ => ih (branch.2 i)).trans_eq (by simp)
      change 3 + ∑ i : Fin 3, usedBits leafBits levels (branch.2 i) ≤ 3 + 4 * reservedBits baseWidth levels
      omega
    | inr branch =>
      have ht : ∑ i : Fin 4, usedBits leafBits levels (branch.2 i) ≤ 4 * reservedBits baseWidth levels :=
        (Finset.sum_le_sum fun i _ => ih (branch.2 i)).trans_eq (by simp)
      exact Nat.add_le_add_left ht 3

private theorem reserved_exact (leaf levels : Nat) : reservedBits leaf levels + 1 = 4 ^ levels * (leaf + 1) := by
  induction levels with
  | zero => simp [reservedBits]
  | succ levels ih =>
    rw [reservedBits, pow_succ, Nat.mul_comm (4 ^ levels) 4, Nat.mul_assoc, ← ih]
    omega

theorem reservation_polynomial (leaf outer : Nat) :
    reservedBits leaf (Nat.log 2 outer + 1) + 1 ≤ (2 * (outer + 1)) ^ 2 * (leaf + 1) := by
  rw [reserved_exact, show (4 : Nat) = 2 ^ 2 from rfl, ← pow_mul, Nat.mul_comm 2, pow_mul]
  have hp := Nat.pow_log_le_add_one 2 outer
  have hb : 2 ^ (Nat.log 2 outer + 1) ≤ 2 * (outer + 1) := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 hp
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)

/-- Counting the accepted expanded witnesses and decoding once recovers
the exact number of outer binary assignments satisfying the parity test. -/
theorem recover_odd_count_with_witnesses {base : Type} [Fintype base] (b : Nat) (verify : (Fin b → Bool) → base → Bool) :
    let levels := Nat.log 2 b + 1
    decode (2 ^ (2 ^ levels)) (eventCount ((Fin b → Bool) × Witness base levels)
      (fun proof => outerCheck levels verify proof = true)) =
      eventCount (Fin b → Bool) (fun x => eventCount base (fun w => verify x w = true) % 2 = 1) := by
  dsimp only
  rw [lifted_outer_witness_count, recover_odd_count_on_bits]

end NPOracle.TodaCountLift
