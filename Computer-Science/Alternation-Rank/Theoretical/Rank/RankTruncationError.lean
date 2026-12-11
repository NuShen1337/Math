import Theoretical.Rank.RankTruncationModel
import Theoretical.Witness.WitnessProbability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace NPOracle.RankTruncation

open BatchAdvice

variable {Ω : Type} [Fintype Ω]

private theorem expand (P : Ω → Prop) [DecidablePred P] :
    eventCount Ω P = ∑ x, if P x then 1 else 0 := by
  classical
  unfold eventCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

/-- Exact accounting for the extra coin. Each overflow tape contributes
one losing outcome, even if the original algorithm was already wrong. -/
theorem losses (out : Ω → Bool) (over : Ω → Prop) (truth : Bool) :
    eventCount (Ω × Bool) (fun z => fallback out over z ≠ truth) =
      2 * eventCount Ω (fun z => ¬over z ∧ out z ≠ truth) + eventCount Ω over := by
  classical
  rw [expand,expand,expand,Finset.mul_sum,← Finset.sum_add_distrib,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : over x <;> cases truth <;> cases e : out x <;> simp [fallback,h,e]

theorem seven_twelfths (out : Ω → Bool) (over : Ω → Prop) (truth : Bool)
    (err : 3 * eventCount Ω (fun z => out z ≠ truth) ≤ Fintype.card Ω)
    (tail : 6 * eventCount Ω over ≤ Fintype.card Ω) :
    12 * eventCount (Ω × Bool) (fun z => fallback out over z ≠ truth) ≤
      5 * Fintype.card (Ω × Bool) := by
  have le : eventCount Ω (fun z => ¬over z ∧ out z ≠ truth) ≤
      eventCount Ω (fun z => out z ≠ truth) := eventCount_mono (fun _ h => h.2)
  rw [losses,Fintype.card_prod,Fintype.card_bool]
  omega

omit [Fintype Ω] in
private theorem first_eq (out : Ω → Bool) (over : Ω → Prop) (truth : Bool)
    (ok : ∀ x, ¬over x → out x = truth) (xs : List Ω) (fair : Bool) :
    first out over xs fair = @ite Bool (∀ x ∈ xs, over x) (Classical.propDecidable _) fair truth := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    change (@ite Bool (over x) (Classical.propDecidable _) (first out over xs fair) (out x)) = _
    rw [ih]
    by_cases hx : over x
    · have eq : (∀ a ∈ x :: xs, over a) ↔ ∀ a ∈ xs, over a := by simp [hx]
      rw [ite_eq_left hx,propext eq]
    · simp [hx,ok _ hx]

private theorem all_over (over : Ω → Prop) (k : Nat) :
    eventCount (Fin k → Ω) (fun ts => ∀ i, over (ts i)) = eventCount Ω over ^ k := by
  let e : {t : Fin k → Ω // ∀ i, over (t i)} ≃ (Fin k → {x : Ω // over x}) :=
    { toFun := fun t i => ⟨t.val i,t.property i⟩
      invFun := fun v => ⟨fun i => (v i).val,fun i => (v i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card,Nat.card_congr e,Nat.card_fun,Nat.card_fin,← eventCount_card]

theorem first_losses (out : Ω → Bool) (over : Ω → Prop) (truth : Bool)
    (ok : ∀ x, ¬over x → out x = truth) (k : Nat) :
    eventCount ((Fin k → Ω) × Bool) (fun z => first out over (List.ofFn z.1) z.2 ≠ truth) =
      eventCount Ω over ^ k := by
  let failed := fun ts : Fin k → Ω => ∀ i, over (ts i)
  have eq (z : (Fin k → Ω) × Bool) :
      first out over (List.ofFn z.1) z.2 = fallback (fun _ => truth) failed z := by
    rw [first_eq out over truth ok]
    have eq : (∀ x ∈ List.ofFn z.1, over x) ↔ failed z.1 := by
      simp [List.mem_ofFn,failed]
    unfold fallback
    rw [propext eq]
  simp only [eq,losses,ne_eq,not_true_eq_false,and_false]
  simp [show eventCount (Fin k → Ω) failed = eventCount Ω over ^ k from all_over over k,
    show eventCount (Fin k → Ω) (fun _ => False) = 0 by simp [eventCount]]

private theorem gain (a b k : Nat) :
    b^(k+1) + (k+1)*a*b^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp [Nat.add_comm]
  | succ k ih =>
    calc
      _ ≤ (b^(k+1) + (k+1)*a*b^k) * (a+b) := by
        rw [show (b^(k+1) + (k+1)*a*b^k) * (a+b) =
          b^(k+1+1) + (k+1+1)*a*b^(k+1) + (k+1)*a^2*b^k by ring]
        exact Nat.le_add_right _ _
      _ ≤ (a+b)^(k+1+1) := by rw [pow_succ (a+b) (k+1)]; exact Nat.mul_le_mul_right _ ih

/-- If one in k tapes fits the budget, try k independent tapes. A fair
fallback on total failure leaves error at most one quarter. -/
theorem first_quarter (out : Ω → Bool) (over : Ω → Prop) (truth : Bool)
    (ok : ∀ x, ¬over x → out x = truth) (k : Nat) (pos : 0 < k)
    (enough : Fintype.card Ω ≤ k * eventCount Ω (fun x => ¬over x)) :
    4 * eventCount ((Fin k → Ω) × Bool) (fun z => first out over (List.ofFn z.1) z.2 ≠ truth) ≤
      Fintype.card ((Fin k → Ω) × Bool) := by
  classical
  have partition : eventCount Ω (fun x => ¬over x) + eventCount Ω over = Fintype.card Ω := by
    rw [expand,expand,← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Ω, (1 : Nat) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : over x <;> simp [h]
      _ = _ := by simp
  rw [first_losses out over truth ok,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  cases k with
  | zero => omega
  | succ k =>
    have g := gain (eventCount Ω (fun x => ¬over x)) (eventCount Ω over) k
    rw [partition] at g
    have e : eventCount Ω over ≤ (k+1) * eventCount Ω (fun x => ¬over x) := by omega
    have step := Nat.mul_le_mul_right (eventCount Ω over ^ k) e
    rw [← pow_succ'] at step
    omega

end NPOracle.RankTruncation
