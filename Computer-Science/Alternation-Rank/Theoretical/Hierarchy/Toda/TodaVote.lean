import Theoretical.Hierarchy.Toda.TodaCountBits
import Mathlib.Algebra.BigOperators.Fin

namespace NPOracle.TodaVote

variable {A B : Type} [Fintype A] [Fintype B]

theorem reindex (e : A ≃ B) {p : A → Prop} {q : B → Prop} (h : ∀ a, p a ↔ q (e a)) :
    eventCount A p = eventCount B q := by
  let f : {a // p a} ≃ {b // q b} :=
    { toFun := fun a => ⟨e a.val, (h _).mp a.property⟩
      invFun := fun b => ⟨e.symm b.val, (h _).mpr (by rw [e.apply_symm_apply]; exact b.property)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val) }
  rw [eventCount_card,eventCount_card,Nat.card_congr f]

theorem total (p : A → Prop) : eventCount A p = ∑ a, indicator (p a) 1 := by
  classical
  unfold eventCount indicator
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem fiber (p : A × B → Prop) :
    eventCount _ p = ∑ a, eventCount B fun b => p (a,b) := by
  simp only [total,Fintype.sum_prod_type]

theorem pair (p : A → Prop) (q : B → Prop) :
    eventCount (A × B) (fun x => p x.1 ∧ q x.2) = eventCount A p * eventCount B q := by
  rw [fiber,total p,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a
  · rw [show (fun b => p a ∧ q b) = q by funext b; simp [h]]
    simp [indicator,h]
  · rw [show (fun b => p a ∧ q b) = fun _ => False by funext b; simp [h]]
    simp [indicator,h,eventCount]

theorem partition {p q u : A → Prop}
    (h : ∀ a, u a ↔ p a ∨ q a) (d : ∀ a, p a → q a → False) :
    eventCount A u = eventCount A p + eventCount A q := by
  simp only [total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [h]
  by_cases hp : p a
  · rw [propext (or_iff_left (show ¬ q a from d a hp))]
    simp [indicator,hp,show ¬q a from d a hp]
  · rw [propext (or_iff_right hp)]
    simp [hp,indicator]

def score {n : Nat} (v : A → Bool) (x : Fin n → A) := ∑ i, (v (x i)).toNat

def reach (ok : A → Prop) (v : A → Bool) (k : Nat) {n : Nat} (x : Fin n → A) :=
  (∀ i, ok (x i)) ∧ k ≤ score v x

noncomputable def ways (ok : A → Prop) (v : A → Bool) (n k : Nat) :=
  eventCount (Fin n → A) (reach ok v k)

theorem recurrence (ok : A → Prop) (v : A → Bool) (n k : Nat) :
    ways ok v (n+1) (k+1) =
      eventCount A (fun a => ok a ∧ v a = true) * ways ok v n k +
      eventCount A (fun a => ok a ∧ v a = false) * ways ok v n (k+1) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  unfold ways
  rw [← reindex e (p := fun a => reach ok v (k+1) (e a))
    (q := reach ok v (k+1)) (fun _ => Iff.rfl),← pair,← pair]
  apply partition
  · rintro ⟨a,x⟩
    simp only [reach,score,e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.forall_fin_succ,
      Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    cases hv : v a <;> simp [Nat.add_comm 1,and_assoc]
  · rintro ⟨a,x⟩ ⟨⟨_,h⟩,_⟩ ⟨⟨_,g⟩,_⟩
    exact Bool.false_ne_true (g.symm.trans h)

/-- A threshold of k successes contributes k factors of two whenever
the one-trial success count is even. -/
theorem divisible (ok : A → Prop) (v : A → Bool)
    (even : 2 ∣ eventCount A (fun a => ok a ∧ v a = true)) (n k : Nat) :
    2^k ∣ ways ok v n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      unfold ways
      rw [total]
      simp [reach,score,indicator]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [recurrence]
      apply dvd_add
      · rw [pow_succ']
        exact Nat.mul_dvd_mul even (ih k)
      · exact dvd_mul_of_dvd_right (ih _) _

end NPOracle.TodaVote
