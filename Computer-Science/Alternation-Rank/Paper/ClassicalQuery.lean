import Statement

namespace NPOracle

private theorem sum_bound (l : List Nat) (b : Nat) (h : ∀ i ∈ l, i ≤ b) :
    l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (by simp [hy])
    omega

private theorem all_zero_schedule (r : Nat) :
    ∃ ks : List Nat, ks.length = r ∧ ks.sum = 0 ∧ (ks.map (fun k => k + 1)).prod = 1 := by
  induction r with
  | zero => exact ⟨[], rfl, rfl, rfl⟩
  | succ r ih =>
    obtain ⟨ks, hlen, hs, hp⟩ := ih
    exact ⟨0 :: ks, by simp [hlen], by simp [hs], by simp [hp]⟩

theorem capacity_necessary {r m l : Nat} (h : ExactIntervalSearch r m l) :
    BatchCapacity r m l := by
  induction h with
  | @stop r m l hl =>
    obtain ⟨ks, hlen, hs, hp⟩ := all_zero_schedule r
    exact ⟨ks, hlen, by simp [hs], by simpa [hp] using hl⟩
  | @batch r m k l parts hlen hsum _ ih =>
    cases hm : parts.max? with
    | none =>
      have hz := List.max?_eq_none_iff.mp hm
      have hzero : l = 0 := by simpa [hz] using hsum.symm
      obtain ⟨ks, hlen, hs, _⟩ := all_zero_schedule (r + 1)
      exact ⟨ks, hlen, by simp [hs], by simp [hzero]⟩
    | some v =>
      have ⟨hmem, hmax⟩ := List.max?_eq_some_iff.mp hm
      obtain ⟨ks, hks, hs, hp⟩ := ih v hmem
      have hl : l ≤ (k + 1) * v := by
        rw [← hsum]
        exact Nat.le_trans (sum_bound parts v hmax) (Nat.mul_le_mul_right _ hlen)
      refine ⟨k :: ks, by simp [hks], ?_, ?_⟩
      · exact Nat.add_le_add_left hs k
      · exact Nat.le_trans hl (Nat.mul_le_mul_left _ hp)

private def partition (pieces cap l : Nat) : List Nat :=
  match pieces with
  | 0 => []
  | k + 1 => min l cap :: partition k cap (l - cap)

private theorem partition_spec (pieces cap l : Nat) (h : l ≤ pieces * cap) :
    (partition pieces cap l).length = pieces ∧
    (partition pieces cap l).sum = l ∧ ∀ s ∈ partition pieces cap l, s ≤ cap := by
  induction pieces generalizing l with
  | zero =>
    have hzero : l = 0 := by simpa using h
    simp [partition, hzero]
  | succ k ih =>
    have hh : l - cap ≤ k * cap := by rw [Nat.succ_mul] at h; omega
    obtain ⟨hl, hs, hp⟩ := ih _ hh
    simp only [partition, List.length_cons, List.sum_cons, hl, hs, List.mem_cons]
    refine ⟨True.intro, by omega, ?_⟩
    intro s he
    rcases he with rfl | hi
    · exact Nat.min_le_right _ _
    · exact hp s hi

theorem search_budget_mono {r m l : Nat} (h : ExactIntervalSearch r m l)
    (m' : Nat) (hm : m ≤ m') : ExactIntervalSearch r m' l := by
  induction h generalizing m' with
  | stop hl => exact .stop hl
  | @batch r m k l parts hc hl _ ih =>
    have he : m' = k + (m' - k) := by omega
    rw [he]
    exact .batch parts hc hl fun s hs => ih s hs _ (by omega)

private theorem plan_of_schedule (ks : List Nat) (l : Nat)
    (h : l ≤ (ks.map (fun k => k + 1)).prod) : ExactIntervalSearch ks.length ks.sum l := by
  induction ks generalizing l with
  | nil => exact .stop h
  | cons k ks ih =>
    let tail := (ks.map (fun k => k + 1)).prod
    let parts := partition (k + 1) tail l
    have ⟨hlen, hsum, hparts⟩ := partition_spec (k + 1) tail l h
    exact .batch parts (Nat.le_of_eq hlen) hsum (fun s hs => ih s (hparts s hs))

theorem exact_round_capacity (r m l : Nat) : ExactIntervalSearch r m l ↔ BatchCapacity r m l :=
  ⟨capacity_necessary, fun ⟨ks, hlen, hs, hp⟩ =>
    hlen ▸ search_budget_mono (plan_of_schedule ks l hp) _ hs⟩

end NPOracle
