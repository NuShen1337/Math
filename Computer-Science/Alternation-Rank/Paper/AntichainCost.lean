import Paper.AntichainCostModel
import Paper.Transcript
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

namespace NPOracle.AntichainCost

variable {n : Nat} {i : Fin n} (G : SignedDAG n)

variable (cmp : History i → History i → Bool)
  (correct : ∀ x y, cmp x y = true ↔ LocalLE G i x y)

include correct in
theorem lookup_spec (p : History i) (xs : List (History i)) :
    ((lookup cmp p xs).1 = true ↔ Covers G xs p) ∧
    (lookup cmp p xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [lookup, Covers]
  | cons x xs ih =>
    unfold Covers at *
    by_cases h : cmp x p = true
    · simp [lookup, h, (correct x p).mp h]
    · simp [lookup, h, ih.1, mt (correct x p).mpr h, ih.2]

theorem prune_spec (p : History i) (xs : List (History i)) :
    prune cmp p xs = (xs.filter (fun x => !(cmp p x)), xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : cmp p x <;> simp [prune, ih, h]

include correct in
theorem update_spec (p : History i) (xs : List (History i)) (hm : Minimal G xs) :
    Minimal G (update cmp p xs).1 ∧
    (∀ q, Covers G (update cmp p xs).1 q ↔ Covers G xs q ∨ LocalLE G i p q) ∧
    (update cmp p xs).2 ≤ 2 * xs.length ∧
    (Covers G xs p → update cmp p xs = (xs, (lookup cmp p xs).2)) := by
  obtain ⟨he, hc⟩ := lookup_spec G cmp correct p xs
  unfold update
  dsimp only
  split
  next h =>
    refine ⟨hm, fun q => ⟨Or.inl, ?_⟩, by dsimp; omega, fun _ => rfl⟩
    obtain ⟨x, hx, hl⟩ := he.mp h
    exact fun a => a.elim id fun hp => ⟨x, hx, localLE_trans hl hp⟩
  next h =>
    rw [prune_spec]
    dsimp only
    refine ⟨?_, fun q => ?_, by omega, fun hp => (h (he.mpr hp)).elim⟩
    · apply List.pairwise_cons.mpr
      refine ⟨?_, List.Pairwise.filter _ hm⟩
      intro x hx
      obtain ⟨hx, hn⟩ := List.mem_filter.mp hx
      exact ⟨fun hl => by simp [(correct p x).mpr hl] at hn,
        fun hl => h (he.mpr ⟨x, hx, hl⟩)⟩
    · constructor
      · rintro ⟨x, hx, hl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr hl
        · exact Or.inl ⟨x, (List.mem_filter.mp hx).1, hl⟩
      · rintro (⟨x, hx, hl⟩ | hl)
        · by_cases ht : cmp p x = true
          · exact ⟨p, by simp, localLE_trans ((correct p x).mp ht) hl⟩
          · exact ⟨x, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simp [ht]⟩), hl⟩
        · exact ⟨p, by simp, hl⟩

theorem projected_nodup {xs : List (History i)} (hm : Minimal G xs) :
    (xs.map (project G)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp _ hm
  intro x y h e
  apply h.1
  intro j
  exact ⟨fun hp ht => (congrFun e ⟨j, Or.inl hp⟩ : x j = y j).symm.trans ht,
    fun hn ht => (congrFun e ⟨j, Or.inr hn⟩ : x j = y j).trans ht⟩

theorem storage {xs : List (History i)} (hm : Minimal G xs) :
    xs.length ≤ 2 ^ Fintype.card (Parent G i) := by
  classical
  simpa using (projected_nodup G hm).length_le_card

theorem total_storage (xs : (j : Fin n) → List (History j))
    (hm : ∀ j, Minimal G (xs j)) :
    (∑ j, (xs j).length) ≤ ∑ j, 2 ^ Fintype.card (Parent G j) :=
  Finset.sum_le_sum fun j _ => storage G (hm j)

include correct in
theorem update_activate {F : System n} (x : Transcript n)
    (xs : List (History i)) (hm : Minimal G xs)
    (hf : ∀ q, Covers G xs q ↔ F i q) (q : History i) :
    Covers G (update cmp (history x i) xs).1 q ↔ Activate G F x i i q := by
  rw [(update_spec G cmp correct (history x i) xs hm).2.1 q, hf]
  exact or_congr Iff.rfl ⟨fun h => ⟨rfl, h⟩, And.right⟩

variable [DecidablePred (G.pos i)] [DecidablePred (G.neg i)]

theorem scan_spec (p q : History i) (js : List (Parent G i)) :
    ((scan G p q js).1 = true ↔ ∀ j ∈ js,
      (G.pos i j.val → p j.val = true → q j.val = true) ∧
      (G.neg i j.val → q j.val = true → p j.val = true)) ∧
    (scan G p q js).2 = 4 * js.length := by
  induction js with
  | nil => simp [scan]
  | cons j js ih =>
    simp only [scan, Bool.and_eq_true, ih.1, ih.2, List.forall_mem_cons, List.length_cons]
    constructor
    · apply and_congr_left'
      cases hp : p j.val <;> cases hq : q j.val <;> simp
    · omega

theorem compareParents_correct (js : List (Parent G i)) (all : ∀ j, j ∈ js)
    (p q : History i) : compareParents G js p q = true ↔ LocalLE G i p q := by
  rw [compareParents, (scan_spec G p q js).1]
  exact ⟨fun h j => ⟨fun hp => (h ⟨j, Or.inl hp⟩ (all _)).1 hp,
    fun hn => (h ⟨j, Or.inr hn⟩ (all _)).2 hn⟩, fun h j _ => h j.val⟩

theorem bit_tests (js : List (Parent G i)) (all : ∀ j, j ∈ js) (nd : js.Nodup)
    (p : History i) (xs : List (History i)) (hm : Minimal G xs) :
    (4 * js.length) * (lookup (compareParents G js) p xs).2 ≤
      4 * Fintype.card (Parent G i) * xs.length ∧
    (4 * js.length) * (update (compareParents G js) p xs).2 ≤
      4 * Fintype.card (Parent G i) * (2 * xs.length) := by
  have h := compareParents_correct G js all
  have hc := Nat.mul_le_mul_left 4 nd.length_le_card
  exact ⟨Nat.mul_le_mul hc (lookup_spec G _ h p xs).2,
    Nat.mul_le_mul hc (update_spec G _ h p xs hm).2.2.1⟩

end NPOracle.AntichainCost
