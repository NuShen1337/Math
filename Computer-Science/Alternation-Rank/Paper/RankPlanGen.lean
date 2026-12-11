import Paper.RankPlanGenModel
import Theoretical.Witness.RankCutPlan
import Paper.BalancedCapacity
import Paper.MonotoneBatches
import Theoretical.Machines.BitOracle.BitPredicates
import Theoretical.Machines.BitOracle.BitWriterState

namespace NPOracle.RankPlanGen

open RankTruncation RankCutPlan ThresholdEncoding SATQueryCertificate RawSATBatch BitEmit
  TodaExistential.Timed

/-! ### Balanced schedule arithmetic -/

theorem batchSize_le (r m : Nat) : batchSize r m ≤ m := by
  unfold batchSize
  cases r with
  | zero => simp
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero r)]
    have hdm := Nat.div_add_mod m (r + 1)
    cases r with
    | zero => simp [Nat.mod_one]
    | succ r' =>
      have h2 : 2 * (m / (r' + 2)) ≤ (r' + 2) * (m / (r' + 2)) :=
        Nat.mul_le_mul_right _ (by omega)
      change m / (r' + 2) + (if 0 < m % (r' + 2) then 1 else 0) ≤ m
      have hdm' : (r' + 2) * (m / (r' + 2)) + m % (r' + 2) = m := hdm
      split <;> omega

private theorem batchSize_rem_div_mod {r m : Nat} (hr : 0 < r) :
    (m - batchSize (r + 1) m) / r = m / (r + 1) ∧
    (m - batchSize (r + 1) m) % r =
      if 0 < m % (r + 1) then m % (r + 1) - 1 else 0 := by
  let u := m / (r + 1)
  let v := m % (r + 1)
  have hdm : (r + 1) * u + v = m := Nat.div_add_mod m (r + 1)
  have hvlt : v < r + 1 := Nat.mod_lt m (Nat.succ_pos r)
  have hru : (r + 1) * u = r * u + u := Nat.succ_mul r u
  by_cases hv : 0 < v
  · have hk : batchSize (r + 1) m = u + 1 := by
      simp [batchSize, u, v, hv]
    have hsub : m - batchSize (r + 1) m = r * u + (v - 1) := by omega
    rw [hsub, ite_eq_left hv, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  · have hv0 : v = 0 := by omega
    have hk : batchSize (r + 1) m = u := by
      simp [batchSize, u, v, hv0]
    have hsub : m - batchSize (r + 1) m = r * u := by omega
    rw [hsub, ite_eq_right hv, Nat.mul_div_right _ hr, Nat.mul_mod_right]
    exact ⟨rfl, rfl⟩

theorem balancedCapacity_succ (r m : Nat) :
    (batchSize (r + 1) m + 1) * balancedCapacity r (m - batchSize (r + 1) m) =
      balancedCapacity (r + 1) m := by
  let u := m / (r + 1)
  let v := m % (r + 1)
  have hvlt : v < r + 1 := Nat.mod_lt m (Nat.succ_pos r)
  cases r with
  | zero =>
    simp [batchSize, balancedCapacity, Nat.mod_one]
  | succ r' =>
    have hr : 0 < r' + 1 := Nat.succ_pos r'
    obtain ⟨hdiv, hmod⟩ := batchSize_rem_div_mod (r := r' + 1) (m := m) hr
    have hrne : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
    have hr2ne : r' + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [balancedCapacity, ite_eq_right hrne, ite_eq_right hr2ne, hdiv, hmod]
    by_cases hv : 0 < v
    · have hk : batchSize (r' + 1 + 1) m = u + 1 := by simp [batchSize, u, v, hv]
      have hexp1 : r' + 1 - (v - 1) = r' + 1 + 1 - v := by omega
      have hexp2 : v - 1 + 1 = v := by omega
      change (batchSize (r' + 1 + 1) m + 1) *
        ((u + 1) ^ (r' + 1 - if 0 < v then v - 1 else 0) *
          (u + 2) ^ (if 0 < v then v - 1 else 0)) =
        (u + 1) ^ (r' + 1 + 1 - v) * (u + 2) ^ v
      rw [hk, ite_eq_left hv, hexp1, ← Nat.mul_left_comm]
      have hp : (u + 1 + 1) * (u + 2) ^ (v - 1) = (u + 2) ^ v := by
        rw [show u + 1 + 1 = u + 2 by omega, ← Nat.pow_succ', Nat.succ_eq_add_one, hexp2]
      rw [hp]
    · have hv0 : v = 0 := by omega
      have hk : batchSize (r' + 1 + 1) m = u := by simp [batchSize, u, v, hv0]
      change (batchSize (r' + 1 + 1) m + 1) *
        ((u + 1) ^ (r' + 1 - if 0 < v then v - 1 else 0) *
          (u + 2) ^ (if 0 < v then v - 1 else 0)) =
        (u + 1) ^ (r' + 1 + 1 - v) * (u + 2) ^ v
      rw [hk, ite_eq_right hv, hv0, Nat.sub_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one,
        Nat.mul_one, ← Nat.pow_succ']

theorem roundBudget_zero (r m : Nat) : roundBudget r m 0 = batchSize r m := by
  unfold roundBudget batchSize
  cases r <;> simp

theorem roundBudget_ge {r m t : Nat} (h : r ≤ t) : roundBudget r m t = 0 := by
  unfold roundBudget
  rw [ite_eq_right (by omega)]

theorem roundBudget_succ_step (r m t : Nat) :
    roundBudget (r + 1) m (t + 1) = roundBudget r (m - batchSize (r + 1) m) t := by
  by_cases ht : t < r
  · have hr : 0 < r := by omega
    obtain ⟨hdiv, hmod⟩ := batchSize_rem_div_mod (r := r) (m := m) hr
    unfold roundBudget
    rw [ite_eq_left (Nat.succ_lt_succ ht), ite_eq_left ht, hdiv, hmod]
    by_cases hv : 0 < m % (r + 1)
    · rw [ite_eq_left hv]
      have hiff : (t + 1 < m % (r + 1)) ↔ (t < m % (r + 1) - 1) := by omega
      by_cases h : t + 1 < m % (r + 1)
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    · rw [ite_eq_right hv, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [roundBudget_ge (by omega), roundBudget_ge (by omega)]

theorem roundBudget_le_m (r m t : Nat) : roundBudget r m t ≤ m := by
  induction t generalizing r m with
  | zero => rw [roundBudget_zero]; exact batchSize_le r m
  | succ t ih =>
    cases r with
    | zero => simp [roundBudget]
    | succ r =>
      rw [roundBudget_succ_step]
      exact (ih r _).trans (Nat.sub_le _ _)

theorem schedule_zero (m : Nat) : schedule 0 m = [] := rfl

theorem schedule_succ (r m : Nat) :
    schedule (r + 1) m = batchSize (r + 1) m :: schedule r (m - batchSize (r + 1) m) := by
  unfold schedule
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, roundBudget_zero]
  congr 1
  apply List.map_congr_left
  intro t _
  exact roundBudget_succ_step r m t

theorem schedule_length (r m : Nat) : (schedule r m).length = r := by
  simp [schedule]

theorem schedule_sum (r m : Nat) : (schedule r m).sum = totalBudget r m := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    rw [schedule_succ, List.sum_cons, ih]
    cases r with
    | zero => simp [batchSize, totalBudget, Nat.mod_one]
    | succ r' =>
      simp only [totalBudget, ite_eq_right (Nat.succ_ne_zero _)]
      have hk : batchSize (r' + 1 + 1) m ≤ m := batchSize_le (r' + 1 + 1) m
      omega

theorem schedule_sum_le (r m : Nat) : (schedule r m).sum ≤ m := by
  rw [schedule_sum]
  unfold totalBudget
  split <;> omega

theorem schedule_product (r m : Nat) : ((schedule r m).map (· + 1)).prod = balancedCapacity r m := by
  induction r generalizing m with
  | zero => simp [schedule, balancedCapacity]
  | succ r ih =>
    rw [schedule_succ, List.map_cons, List.prod_cons, ih, balancedCapacity_succ]

theorem schedule_balanced {r m t₁ t₂ : Nat} (h₁ : t₁ < r) (h₂ : t₂ < r) :
    roundBudget r m t₁ ≤ roundBudget r m t₂ + 1 := by
  unfold roundBudget
  rw [ite_eq_left h₁, ite_eq_left h₂]
  split <;> split <;> omega

theorem prefixBudget_zero (r m : Nat) : prefixBudget r m 0 = 0 := by
  unfold prefixBudget; split <;> simp

theorem prefixBudget_succ {r m t : Nat} (h : t < r) :
    prefixBudget r m (t + 1) = prefixBudget r m t + roundBudget r m t := by
  have hr : r ≠ 0 := by omega
  unfold prefixBudget roundBudget
  simp only [ite_eq_right hr, ite_eq_left h, Nat.succ_mul]
  by_cases hv : t < m % r
  · rw [ite_eq_left hv]; omega
  · rw [ite_eq_right hv]; omega

theorem prefixBudget_self (r m : Nat) : prefixBudget r m r = totalBudget r m := by
  unfold prefixBudget totalBudget
  cases r with
  | zero => rfl
  | succ r =>
    simp only [ite_eq_right (Nat.succ_ne_zero r)]
    have hlt : m % (r + 1) < r + 1 := Nat.mod_lt m (Nat.succ_pos r)
    rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
    exact Nat.div_add_mod m (r + 1)

theorem prefixBudget_mono (r m : Nat) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    prefixBudget r m t₁ ≤ prefixBudget r m t₂ := by
  unfold prefixBudget
  split
  · exact le_rfl
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (by omega)

theorem prefixBudget_le_total {r m t : Nat} (h : t ≤ r) :
    prefixBudget r m t ≤ totalBudget r m := by
  rw [← prefixBudget_self r m]
  exact prefixBudget_mono r m h

theorem prefixBudget_add_roundBudget_le {r m t : Nat} (h : t < r) :
    prefixBudget r m t + roundBudget r m t ≤ totalBudget r m := by
  rw [← prefixBudget_succ h]
  exact prefixBudget_le_total h

theorem prefixBudget_le_m {r m t : Nat} (h : t ≤ r) :
    prefixBudget r m t ≤ m := by
  refine (prefixBudget_le_total h).trans ?_
  unfold totalBudget; split <;> omega

/-! ### Overflow-free interval splitting and capacity test -/

theorem offset_zero (len k : Nat) : offset len k 0 = 0 := by
  simp [offset]

theorem offset_succ (len k j : Nat) : offset len k (j + 1) = offset len k j + chunkLen len k j := by
  unfold offset chunkLen
  rw [Nat.succ_mul]
  by_cases h : j < len % (k + 1)
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

theorem offset_mono (len k : Nat) {i j : Nat} (h : i ≤ j) : offset len k i ≤ offset len k j := by
  unfold offset
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (by omega)

theorem offset_last (len k : Nat) : offset len k (k + 1) = len := by
  unfold offset
  have hlt : len % (k + 1) < k + 1 := Nat.mod_lt len (Nat.succ_pos k)
  rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
  exact Nat.div_add_mod len (k + 1)

theorem offset_le {len k j : Nat} (h : j ≤ k + 1) : offset len k j ≤ len :=
  (offset_mono len k h).trans (offset_last len k).le

theorem ceil_div_le_iff (len k C : Nat) : (len + k) / (k + 1) ≤ C ↔ len ≤ (k + 1) * C := by
  constructor
  · intro h
    have h1 := Nat.div_add_mod (len + k) (k + 1)
    have h2 : (len + k) % (k + 1) ≤ k := by
      have hm : (len + k) % (k + 1) < k + 1 := Nat.mod_lt (len + k) (Nat.succ_pos k)
      omega
    have h3 : (k + 1) * ((len + k) / (k + 1)) ≤ (k + 1) * C := Nat.mul_le_mul_left _ h
    omega
  · intro h
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos k), Nat.mul_comm (C + 1), Nat.mul_succ]
    rw [Nat.succ_eq_add_one]
    omega

theorem ceil_div_le (len k : Nat) : (len + k) / (k + 1) ≤ len := by
  rw [ceil_div_le_iff]
  exact Nat.le_mul_of_pos_left len (Nat.succ_pos k)

theorem chunkLen_le_ceil (len k j : Nat) : chunkLen len k j ≤ (len + k) / (k + 1) := by
  unfold chunkLen
  have hdm := Nat.div_add_mod len (k + 1)
  have hlt : len % (k + 1) < k + 1 := Nat.mod_lt len (Nat.succ_pos k)
  by_cases hr : j < len % (k + 1)
  · rw [ite_eq_left hr]
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos k), Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (k + 1)]
    omega
  · rw [ite_eq_right hr, Nat.add_zero]
    exact Nat.div_le_div_right (Nat.le_add_right len k)

theorem chunkLen_le_of_mul {len k j C : Nat} (h : len ≤ (k + 1) * C) : chunkLen len k j ≤ C :=
  (chunkLen_le_ceil len k j).trans ((ceil_div_le_iff len k C).mpr h)

theorem cut_mono (lo len k : Nat) {i j : Nat} (h : i ≤ j) : cut lo len k i ≤ cut lo len k j :=
  Nat.add_le_add_left (offset_mono len k (Nat.succ_le_succ h)) lo

theorem cut_bounds {lo len k j : Nat} (h : j < k) : lo ≤ cut lo len k j ∧ cut lo len k j ≤ lo + len :=
  ⟨Nat.le_add_right _ _, Nat.add_le_add_left (offset_le (by omega)) lo⟩

theorem fitsBudget_eq (len r m : Nat) :
    fitsBudget len r m = decide (len ≤ balancedCapacity r m) := by
  induction r generalizing len m with
  | zero => simp [fitsBudget, balancedCapacity]
  | succ r ih =>
    unfold fitsBudget
    dsimp only
    rw [ih, ← balancedCapacity_succ r m]
    exact decide_eq_decide.mpr (ceil_div_le_iff _ _ _)

theorem balancedCapacity_mono_right {r m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    balancedCapacity r m₁ ≤ balancedCapacity r m₂ := by
  apply (balanced_capacity_exact r m₂ _).mp
  exact ⟨schedule r m₁, schedule_length r m₁, (schedule_sum_le r m₁).trans h,
    (schedule_product r m₁).ge⟩

theorem balancedCapacity_self_ge (a : Nat) {r : Nat} (hr : 0 < r) :
    a + 1 ≤ balancedCapacity r a := by
  apply (balanced_capacity_exact r a (a + 1)).mp
  refine ⟨a :: List.replicate (r - 1) 0, ?_, ?_, ?_⟩
  · simp; omega
  · simp
  · simp

theorem balancedCapacity_clamp_budget (a r m : Nat) (h : a + 1 ≤ balancedCapacity r m) :
    a + 1 ≤ balancedCapacity r (min m a) := by
  cases r with
  | zero => simpa [balancedCapacity] using h
  | succ r =>
    by_cases hma : m ≤ a
    · rwa [Nat.min_eq_left hma]
    · rw [Nat.min_eq_right (by omega)]
      exact balancedCapacity_self_ge a (Nat.succ_pos r)

theorem balancedCapacity_clamp_rounds (r m : Nat) :
    balancedCapacity (min r m) m = balancedCapacity r m := by
  by_cases hrm : r ≤ m
  · rw [Nat.min_eq_left hrm]
  · rw [Nat.min_eq_right (by omega)]
    have hrne : r ≠ 0 := by omega
    have hdiv : m / r = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : m % r = m := Nat.mod_eq_of_lt (by omega)
    cases m with
    | zero => simp [balancedCapacity, hdiv, hmod]
    | succ m =>
      simp only [balancedCapacity, ite_eq_right (Nat.succ_ne_zero m), ite_eq_right hrne,
        Nat.div_self (Nat.succ_pos m), Nat.mod_self, Nat.sub_zero, Nat.pow_zero, Nat.mul_one,
        hdiv, hmod, Nat.zero_add, Nat.one_pow, Nat.one_mul]

theorem balancedCapacity_clamp (a r m : Nat) (h : a + 1 ≤ balancedCapacity r m) :
    a + 1 ≤ balancedCapacity (min r (min m a)) (min m a) := by
  rw [balancedCapacity_clamp_rounds]
  exact balancedCapacity_clamp_budget a r m h

private theorem count_false_monotone (n : Nat) (p : Nat → Bool)
    (hmono : ∀ i j, i ≤ j → p i = true → p j = true) :
    let k := ∑ i : Fin n, if !p i.val then 1 else 0
    k ≤ n ∧ (∀ j, j < k → p j = false) ∧ (∀ j, k ≤ j → j < n → p j = true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hk, hlt, hge⟩ := ih
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set k := ∑ i : Fin n, if !p i.val then 1 else 0
    by_cases hp : p n = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_zero]
      refine ⟨by omega, hlt, fun j hj1 hj2 => ?_⟩
      by_cases hjn : j = n
      · subst hjn; exact hp
      · exact hge j hj1 (by omega)
    · have hpf : p n = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.not_false, ite_true]
      have hkn : k = n := by
        by_contra hne
        have htrue := hge k le_rfl (by omega)
        have := hmono k n (by omega) htrue
        rw [hpf] at this
        cases this
      refine ⟨by omega, fun j hj => ?_, fun j hj1 hj2 => by omega⟩
      by_cases hjn : j = n
      · subst hjn; exact hpf
      · exact hlt j (by omega)

theorem minBudget_le (a r : Nat) : minBudget a r ≤ a := by
  unfold minBudget
  refine (Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) =>
    show (if !fitsBudget (a + 1) (min r a) m.val then 1 else 0) ≤ 1 by split <;> omega).trans ?_
  simp

theorem minBudget_spec {a r : Nat} (h : a = 0 ∨ 0 < r) :
    a + 1 ≤ balancedCapacity r (minBudget a r) ∧
    ∀ m, m < minBudget a r → balancedCapacity r m < a + 1 := by
  let p := fun m => fitsBudget (a + 1) (min r a) m
  have hmono : ∀ i j, i ≤ j → p i = true → p j = true := by
    intro i j hij hi
    simp only [p, fitsBudget_eq, decide_eq_true_eq] at hi ⊢
    exact hi.trans (balancedCapacity_mono_right hij)
  have hcf := count_false_monotone a p hmono
  dsimp only at hcf
  obtain ⟨hle, hlt, hge⟩ := hcf
  have hfit_eq (m : Nat) (hma : m ≤ a) :
      p m = decide (a + 1 ≤ balancedCapacity r m) := by
    simp only [p, fitsBudget_eq]
    by_cases hra : r ≤ a
    · rw [Nat.min_eq_left hra]
    · rw [Nat.min_eq_right (by omega)]
      have h1 : balancedCapacity a m = balancedCapacity (min a m) m :=
        (balancedCapacity_clamp_rounds a m).symm
      have h2 : balancedCapacity r m = balancedCapacity (min r m) m :=
        (balancedCapacity_clamp_rounds r m).symm
      rw [h1, h2, Nat.min_eq_right hma, Nat.min_eq_right (by omega)]
  have ha_ok : a + 1 ≤ balancedCapacity r a := by
    rcases h with rfl | hr
    · simp [balancedCapacity]
    · exact balancedCapacity_self_ge a hr
  change minBudget a r ≤ a at hle
  constructor
  · by_cases heq : minBudget a r = a
    · rw [heq]; exact ha_ok
    · have ht : p (minBudget a r) = true := hge _ le_rfl (by omega)
      rw [hfit_eq _ hle, decide_eq_true_eq] at ht
      exact ht
  · intro m hm
    have hf : p m = false := hlt m hm
    rw [hfit_eq m (by omega), decide_eq_false_iff_not] at hf
    omega

theorem minBudget_exact {a r m : Nat} (h : a = 0 ∨ 0 < r) :
    a + 1 ≤ balancedCapacity r m ↔ minBudget a r ≤ m := by
  obtain ⟨hok, hmin⟩ := minBudget_spec h
  constructor
  · intro hm
    by_contra hlt
    have := hmin m (by omega)
    omega
  · intro hm
    exact hok.trans (balancedCapacity_mono_right hm)

/-! ### Search state invariants, execution, and `buildPlan` correctness -/

private theorem count_true_antitone (k : Nat) (f : Nat → Bool)
    (hf : ∀ i j, i ≤ j → f j = true → f i = true) :
    let idx := ((List.range k).map f).count true
    idx ≤ k ∧ (∀ j, j < idx → f j = true) ∧ (∀ j, idx ≤ j → j < k → f j = false) := by
  have h := count_false_monotone k (fun j => !f j) (fun i j hij hi => by
    simp only [Bool.not_eq_true'] at hi ⊢
    cases hfj : f j with
    | false => rfl
    | true => rw [hf i j hij hfj] at hi; cases hi)
  have heq : ((List.range k).map f).count true = ∑ i : Fin k, if !(!f i.val) then 1 else 0 := by
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.count_append, Fin.sum_univ_castSucc, ih]
      simp only [List.map_singleton, Fin.val_castSucc, Fin.val_last, Bool.not_not]
      cases f k <;> simp
  rw [heq]
  refine ⟨h.1, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · have := h.2.1 j hj; simpa using this
  · have := h.2.2 j hj1 hj2; simpa using this

theorem advance_bounds (st : State) (idx : Nat) :
    (st.advance idx).lo + (st.advance idx).len ≤ st.lo + st.len ∧
    (st.advance idx).rounds ≤ st.rounds ∧
    (st.advance idx).budget ≤ st.budget ∧
    st.lo ≤ (st.advance idx).lo := by
  unfold State.advance
  split
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · dsimp only
    have hsum : offset st.len st.batch (min idx st.batch) +
        chunkLen st.len st.batch (min idx st.batch) =
        offset st.len st.batch (min idx st.batch + 1) := (offset_succ _ _ _).symm
    have hoff := offset_le (len := st.len) (k := st.batch) (j := min idx st.batch + 1) (by omega)
    omega

theorem step_bounds (st : State) (answers : List Bool) :
    (st.step answers).lo + (st.step answers).len ≤ st.lo + st.len ∧
    (st.step answers).rounds ≤ st.rounds ∧
    (st.step answers).budget ≤ st.budget :=
  let h := advance_bounds st ((answers.take st.batch).count true)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem encodeState_length (st : State) :
    (encodeState st).length = st.lo + st.len + st.rounds + st.budget + 4 := by
  simp only [encodeState, List.length_append, unary_length]
  omega

theorem encodeState_length_step (st : State) (answers : List Bool) :
    (encodeState (st.step answers)).length ≤ (encodeState st).length := by
  rw [encodeState_length, encodeState_length]
  have h := step_bounds st answers
  omega

theorem step_oracle_correct (st : State) (oracle : Nat → Bool) (v : Nat)
    (hr : 0 < st.rounds) (hlo : st.lo ≤ v) (hhi : v < st.lo + st.len)
    (hcap : st.len ≤ balancedCapacity st.rounds st.budget)
    (ho : ∀ c, c ≤ st.lo + st.len → oracle c = decide (c ≤ v)) :
    let st' := st.step (st.oracleReplies oracle)
    st'.lo ≤ v ∧ v < st'.lo + st'.len ∧
    st'.len ≤ balancedCapacity st'.rounds st'.budget ∧
    st'.lo + st'.len ≤ st.lo + st.len ∧
    st'.rounds = st.rounds - 1 ∧ st'.budget = st.budget - st.batch := by
  set k := st.batch
  let f : Nat → Bool := fun j => if j < k then oracle (st.cut j) else false
  have hreplies : (st.oracleReplies oracle).take k = (List.range k).map (fun j => oracle (st.cut j)) := by
    unfold State.oracleReplies State.cuts
    rw [List.map_map, List.take_of_length_le (by simp [k])]
    rfl
  have hcount_eq : ((List.range k).map (fun j => oracle (st.cut j))).count true =
      ((List.range k).map f).count true := by
    congr 1
    apply List.map_congr_left
    intro j hj
    have hjk : j < k := List.mem_range.mp hj
    simp [f, hjk]
  have hfeval (j : Nat) (hjk : j < k) : f j = decide (st.cut j ≤ v) := by
    simp only [f, ite_eq_left hjk]
    exact ho _ (cut_bounds hjk).2
  have hanti : ∀ i j, i ≤ j → f j = true → f i = true := by
    intro i j hij hfj
    by_cases hjk : j < k
    · have hik : i < k := by omega
      rw [hfeval j hjk, decide_eq_true_eq] at hfj
      rw [hfeval i hik, decide_eq_true_eq]
      exact (cut_mono _ _ _ hij).trans hfj
    · simp [f, hjk] at hfj
  obtain ⟨hidx_le, hidx_lt, hidx_ge⟩ := count_true_antitone k f hanti
  set idx := ((List.range k).map f).count true
  have hrne : st.rounds ≠ 0 := by omega
  have hst' : st.step (st.oracleReplies oracle) =
      ⟨st.lo + offset st.len k idx, chunkLen st.len k idx, st.rounds - 1, st.budget - k⟩ := by
    unfold State.step State.advance
    rw [ite_eq_right hrne]
    dsimp only
    change State.mk (st.lo + offset st.len k (min (((st.oracleReplies oracle).take k).count true) k))
      (chunkLen st.len k (min (((st.oracleReplies oracle).take k).count true) k))
      (st.rounds - 1) (st.budget - k) = _
    rw [hreplies, hcount_eq, Nat.min_eq_left hidx_le]
  have hlo' : st.lo + offset st.len k idx ≤ v := by
    cases hidx : idx with
    | zero => simpa [offset_zero] using hlo
    | succ i =>
      have ht := hidx_lt i (by omega)
      rw [hfeval i (by omega), decide_eq_true_eq] at ht
      exact ht
  have hhi' : v < st.lo + offset st.len k idx + chunkLen st.len k idx := by
    rw [Nat.add_assoc, ← offset_succ]
    by_cases hlt : idx < k
    · have hf := hidx_ge idx le_rfl hlt
      rw [hfeval idx hlt, decide_eq_false_iff_not] at hf
      change ¬ st.lo + offset st.len k (idx + 1) ≤ v at hf
      omega
    · have heq : idx = k := by omega
      rw [heq, offset_last]
      exact hhi
  have hcap' : chunkLen st.len k idx ≤ balancedCapacity (st.rounds - 1) (st.budget - k) := by
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrne
    rw [Nat.succ_eq_add_one] at hr'
    rw [hr', Nat.add_sub_cancel] at ⊢
    rw [hr'] at hcap
    apply chunkLen_le_of_mul
    have hrec := balancedCapacity_succ r' st.budget
    have hk' : k = batchSize (r' + 1) st.budget := by simp [k, State.batch, hr']
    rw [hk', hrec]
    exact hcap
  have hbound' : st.lo + offset st.len k idx + chunkLen st.len k idx ≤ st.lo + st.len := by
    rw [Nat.add_assoc, ← offset_succ]
    exact Nat.add_le_add_left (offset_le (by omega)) _
  dsimp only
  rw [hst']
  exact ⟨hlo', hhi', hcap', hbound', rfl, rfl⟩

theorem run_succ_left (oracle : Nat → Bool) (t : Nat) (st : State) :
    run oracle (t + 1) st = run oracle t (st.step (st.oracleReplies oracle)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run oracle (t + 1) st).step ((run oracle (t + 1) st).oracleReplies oracle) = _
    rw [ih]
    rfl

theorem run_correct (oracle : Nat → Bool) (st : State) (v : Nat) (t : Nat)
    (ht : t ≤ st.rounds) (hlo : st.lo ≤ v) (hhi : v < st.lo + st.len)
    (hcap : st.len ≤ balancedCapacity st.rounds st.budget)
    (ho : ∀ c, c ≤ st.lo + st.len → oracle c = decide (c ≤ v)) :
    let st' := run oracle t st
    st'.lo ≤ v ∧ v < st'.lo + st'.len ∧
    st'.len ≤ balancedCapacity st'.rounds st'.budget ∧
    st'.lo + st'.len ≤ st.lo + st.len ∧
    st'.rounds = st.rounds - t := by
  induction t with
  | zero => exact ⟨hlo, hhi, hcap, le_rfl, (Nat.sub_zero _).symm⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (Nat.le_of_succ_le ht)
    have hstep := step_oracle_correct (run oracle t st) oracle v (by omega) h1 h2 h3
      (fun c hc => ho c (hc.trans h4))
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1.trans h4, ?_⟩
    change (run oracle t st |>.step _).rounds = st.rounds - (t + 1)
    omega

theorem run_exact (oracle : Nat → Bool) {a r m v : Nat}
    (hv : v ≤ a) (hcap : a + 1 ≤ balancedCapacity r m)
    (ho : ∀ c, c ≤ a + 1 → oracle c = decide (c ≤ v)) :
    (run oracle r (initState a r m)).lo = v ∧ (run oracle r (initState a r m)).len = 1 := by
  obtain ⟨h1, h2, h3, _, h5⟩ := run_correct oracle (initState a r m) v r le_rfl
    (Nat.zero_le v) (by simp [initState]; omega) hcap (by simpa [initState] using ho)
  have h5' : (run oracle r (initState a r m)).rounds = 0 := by
    simpa [initState, Nat.sub_self] using h5
  rw [h5'] at h3
  simp only [balancedCapacity, ite_true] at h3
  omega

private theorem runTranscript_step_state (resp : Nat → List Bool) (a r m t : Nat) (ht : t ≤ r) :
    let st := runTranscript resp t (initState a r m)
    st.rounds = r - t ∧ st.lo + st.len ≤ a + 1 ∧
    (∀ i, roundBudget st.rounds st.budget i = roundBudget r m (t + i)) := by
  induction t with
  | zero =>
    simp [runTranscript, initState]
  | succ t ih =>
    obtain ⟨hr, hlen, hrb⟩ := ih (Nat.le_of_succ_le ht)
    set prev := runTranscript resp t (initState a r m)
    have hpr : prev.rounds = (r - (t + 1)) + 1 := by omega
    have hstep := step_bounds prev (resp t)
    have hne : prev.rounds ≠ 0 := by omega
    have hrounds : (prev.step (resp t)).rounds = r - (t + 1) := by
      simp [State.step, State.advance, ite_eq_right hne]; omega
    have hbudget : (prev.step (resp t)).budget = prev.budget - batchSize prev.rounds prev.budget := by
      simp [State.step, State.advance, State.batch, ite_eq_right hne]
    refine ⟨hrounds, hstep.1.trans hlen, fun i => ?_⟩
    change roundBudget (prev.step (resp t)).rounds (prev.step (resp t)).budget i = _
    rw [hrounds, hbudget, hpr, ← roundBudget_succ_step, ← hpr, hrb (i + 1)]
    congr 1; omega

theorem runTranscript_budgets (resp : Nat → List Bool) (a r m t : Nat) (ht : t ≤ r) :
    (runTranscript resp t (initState a r m)).rounds = r - t ∧
    (runTranscript resp t (initState a r m)).batch = roundBudget r m t ∧
    (runTranscript resp t (initState a r m)).lo +
      (runTranscript resp t (initState a r m)).len ≤ a + 1 := by
  obtain ⟨hr, hlen, hrb⟩ := runTranscript_step_state resp a r m t ht
  refine ⟨hr, ?_, hlen⟩
  rw [State.batch, ← roundBudget_zero, hrb 0, Nat.add_zero]

theorem runTranscript_cuts_bounded (resp : Nat → List Bool) {a r m t j : Nat}
    (ht : t < r) (hj : j < roundBudget r m t) :
    (runTranscript resp t (initState a r m)).cut j ≤ a + 1 := by
  have hb := runTranscript_budgets resp a r m t (Nat.le_of_lt ht)
  exact (cut_bounds (by rw [hb.2.1]; exact hj)).2.trans hb.2.2

theorem runTranscript_total_queries (resp : Nat → List Bool) (a r m : Nat) :
    (∑ t : Fin r, (runTranscript resp t.val (initState a r m)).batch) = totalBudget r m := by
  rw [← schedule_sum, schedule, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact (runTranscript_budgets resp a r m i (by simp at h2; omega)).2.1

private theorem runTranscript_congr {f g : Nat → List Bool} {st : State} {t : Nat}
    (h : ∀ i, i < t → f i = g i) : runTranscript f t st = runTranscript g t st := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runTranscript, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]

theorem run_eq_runTranscript (oracle : Nat → Bool) (t : Nat) (st : State) :
    run oracle t st = runTranscript (fun i => (run oracle i st).oracleReplies oracle) t st := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, runTranscript, ← ih]

theorem run_batch (oracle : Nat → Bool) (a r m t : Nat) (ht : t ≤ r) :
    (run oracle t (initState a r m)).batch = roundBudget r m t := by
  rw [run_eq_runTranscript]
  exact (runTranscript_budgets _ a r m t ht).2.1

private theorem flatMap_finRange_length_prefix {r m : Nat} (resp : ScheduleTranscript r m)
    (t : Nat) (ht : t ≤ r) :
    (((List.finRange r).take t).flatMap fun u => List.ofFn (resp u)).length =
      prefixBudget r m t := by
  induction t with
  | zero => simp [prefixBudget_zero]
  | succ t ih =>
    have hlt : t < r := ht
    have htk : (List.finRange r).take (t + 1) =
        (List.finRange r).take t ++ [⟨t, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hlt)]
      simp
    rw [htk, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (Nat.le_of_lt hlt), List.length_ofFn, prefixBudget_succ hlt]

theorem encodeTranscript_length {r m : Nat} (resp : ScheduleTranscript r m) :
    (encodeTranscript resp).length = totalBudget r m := by
  unfold encodeTranscript
  have h := flatMap_finRange_length_prefix resp r le_rfl
  rwa [List.take_of_length_le (by simp), prefixBudget_self] at h

theorem encodeTranscript_slice {r m : Nat} (resp : ScheduleTranscript r m)
    {t : Nat} (ht : t < r) :
    ((encodeTranscript resp).drop (prefixBudget r m t)).take (roundBudget r m t) =
      List.ofFn (resp ⟨t, ht⟩) := by
  have hsplit : List.finRange r =
      (List.finRange r).take t ++ ⟨t, ht⟩ :: (List.finRange r).drop (t + 1) := by
    have hlt : t < (List.finRange r).length := by simp [ht]
    have hdrop : (List.finRange r).drop t = ⟨t, ht⟩ :: (List.finRange r).drop (t + 1) := by
      simpa using List.drop_eq_getElem_cons hlt
    rw [← hdrop, List.take_append_drop]
  unfold encodeTranscript
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons,
    List.drop_left' (flatMap_finRange_length_prefix resp t (Nat.le_of_lt ht)),
    List.take_left' List.length_ofFn]

theorem ofFn_oracleTranscriptFlat (a r m : Nat) (oracle : Nat → Bool) :
    List.ofFn (oracleTranscriptFlat a r m oracle) =
      encodeTranscript (oracleTranscript a r m oracle) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, encodeTranscript_length]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp [oracleTranscriptFlat, List.getElem?_eq_getElem h2]

theorem ofFn_oraclePast (a r m : Nat) (oracle : Nat → Bool) {t : Nat} (ht : t ≤ r) :
    List.ofFn (oraclePast a r m oracle t) =
      (encodeTranscript (oracleTranscript a r m oracle)).take (prefixBudget r m t) := by
  have hlen : prefixBudget r m t ≤ (encodeTranscript (oracleTranscript a r m oracle)).length := by
    rw [encodeTranscript_length]
    exact prefixBudget_le_total ht
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_take, Nat.min_eq_left hlen]
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getElem_take]
    unfold oraclePast
    have hi : i < (encodeTranscript (oracleTranscript a r m oracle)).length := by simp at h1; omega
    rw [show (⟨i, by simpa using h1⟩ : Fin (prefixBudget r m t)).val = i from rfl,
      List.getElem?_eq_getElem hi, Option.getD_some]

theorem run_eq_runFlat (a r m : Nat) (oracle : Nat → Bool) {t : Nat} (ht : t ≤ r) :
    run oracle t (initState a r m) =
      runFlat a r m (encodeTranscript (oracleTranscript a r m oracle)) t := by
  rw [run_eq_runTranscript, runFlat]
  apply runTranscript_congr
  intro i hi
  have hir : i < r := by omega
  rw [encodeTranscript_slice _ hir]
  unfold State.oracleReplies State.cuts oracleTranscript
  rw [run_batch oracle a r m i (Nat.le_of_lt hir)]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp

theorem runFlat_take (a r m : Nat) (bits : List Bool) {t : Nat} (ht : t ≤ r) :
    runFlat a r m (bits.take (prefixBudget r m t)) t = runFlat a r m bits t := by
  unfold runFlat
  apply runTranscript_congr
  intro i hi
  have hir : i < r := by omega
  have hle : prefixBudget r m i + roundBudget r m i ≤ prefixBudget r m t := by
    rw [← prefixBudget_succ hir]
    exact prefixBudget_mono r m hi
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem runFlat_past_eq (a r m : Nat) (oracle : Nat → Bool) {t : Nat} (ht : t ≤ r) :
    runFlat a r m (List.ofFn (oraclePast a r m oracle t)) t =
      run oracle t (initState a r m) := by
  rw [ofFn_oraclePast a r m oracle ht, runFlat_take a r m _ ht, ← run_eq_runFlat a r m oracle ht]

theorem runFlat_full_eq (a r m : Nat) (oracle : Nat → Bool) :
    runFlat a r m (List.ofFn (oracleTranscriptFlat a r m oracle)) r =
      run oracle r (initState a r m) := by
  rw [ofFn_oracleTranscriptFlat, ← run_eq_runFlat a r m oracle le_rfl]

theorem canonicalCut_realizes (a : Nat) : RankCutPlan.realizes (canonicalCut a) := by
  intro q
  have h := count_false_monotone (a + 1)
    (fun i => if hi : i < a + 1 then q.answer ⟨i, hi⟩ else true)
    (fun i j hij hi => by
      split at hi
      · rename_i hia
        split
        · exact q.preserves ⟨i, hia⟩ ⟨j, ‹_›⟩ hij hi
        · rfl
      · split
        · omega
        · rfl)
  have heq : canonicalCut a q = ∑ i : Fin (a + 1),
      if !(if hi : i.val < a + 1 then q.answer ⟨i.val, hi⟩ else true) then 1 else 0 := by
    unfold canonicalCut
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
    cases q.answer i <;> rfl
  rw [heq]
  refine ⟨h.1, fun i => ?_⟩
  by_cases hc : (∑ j : Fin (a + 1), if !(if hj : j.val < a + 1 then q.answer ⟨j.val, hj⟩ else true) then 1 else 0) ≤ i.val
  · rw [decide_eq_true hc]
    have ht := h.2.2 i.val hc i.isLt
    simpa [i.isLt] using ht
  · rw [decide_eq_false hc]
    have hf := h.2.1 i.val (by omega)
    simpa [i.isLt] using hf

theorem canonicalCut_cutTest {a c : Nat} (hc : c ≤ a + 1) : canonicalCut a (cutTest a c) = c := by
  obtain ⟨hle, hcorr⟩ := canonicalCut_realizes a (cutTest a c)
  set c' := canonicalCut a (cutTest a c)
  by_contra hne
  by_cases hlt : c' < c
  · have h := hcorr ⟨c', by omega⟩
    simp [cutTest] at h
    omega
  · have h := hcorr ⟨c, by omega⟩
    have : ¬ c' ≤ c := by omega
    simp [cutTest, this] at h

private theorem eval_cast_plan {a r m m' : Nat} (h : m = m')
    (c : Test a → Nat) (oracle : Nat → Bool) (p : Plan a r m) :
    RankCutPlan.eval c oracle (h ▸ p) = RankCutPlan.eval c oracle p := by
  subst h; rfl

theorem buildPlanFrom_eval (a lo len : Nat) (bottom : Bool) (r m : Nat)
    (hbound : lo + len ≤ a + 1) (oracle : Nat → Bool) :
    RankCutPlan.eval (canonicalCut a) oracle (buildPlanFrom a lo len bottom r m) =
      decideParity bottom (run oracle r ⟨lo, len, r, m⟩) := by
  induction r generalizing lo len m with
  | zero => rfl
  | succ r ih =>
    unfold buildPlanFrom
    dsimp only
    rw [eval_cast_plan, RankCutPlan.eval, List.map_map, run_succ_left]
    set k := batchSize (r + 1) m
    have hmap : ((List.range k).map ((fun q => oracle (canonicalCut a q)) ∘
        fun j => cutTest a (cut lo len k j))) =
        (State.mk lo len (r + 1) m).oracleReplies oracle := by
      unfold State.oracleReplies State.cuts State.cut State.batch
      rw [List.map_map]
      apply List.map_congr_left
      intro j hj
      have hjk : j < k := List.mem_range.mp hj
      change oracle (canonicalCut a (cutTest a (cut lo len k j))) = oracle (cut lo len k j)
      rw [canonicalCut_cutTest ((cut_bounds hjk).2.trans hbound)]
    rw [hmap]
    set idx := min (((State.mk lo len (r + 1) m).oracleReplies oracle).take k |>.count true) k
    have hstep_eq : (State.mk lo len (r + 1) m).step ((State.mk lo len (r + 1) m).oracleReplies oracle) =
        ⟨lo + offset len k idx, chunkLen len k idx, r, m - k⟩ := by
      simp [State.step, State.advance, State.batch, k, idx]
    rw [hstep_eq]
    apply ih
    have hb := advance_bounds ⟨lo, len, r + 1, m⟩
      (((State.mk lo len (r + 1) m).oracleReplies oracle).take k |>.count true)
    simp only [State.advance, State.batch, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ite_false] at hb
    exact hb.1.trans hbound

theorem buildPlan_eval (a r m : Nat) (bottom : Bool) (oracle : Nat → Bool) :
    RankCutPlan.eval (canonicalCut a) oracle (buildPlan a r m bottom) =
      decideParity bottom (run oracle r (initState a r m)) :=
  buildPlanFrom_eval a 0 (a + 1) bottom r m (by omega) oracle

theorem buildPlan_parity (a r m : Nat) (bottom : Bool) (hcap : a + 1 ≤ balancedCapacity r m)
    (i : Fin (a + 1)) :
    (buildPlan a r m bottom).eval i = Bool.xor bottom (i.val % 2 == 1) := by
  rw [← RankCutPlan.replay (canonicalCut_realizes a) (buildPlan a r m bottom) i
    (fun k => decide (k ≤ i.val)) (fun _ _ => rfl), buildPlan_eval]
  obtain ⟨hlo, _⟩ := run_exact (fun k => decide (k ≤ i.val)) (Nat.le_of_lt_succ i.isLt) hcap
    (fun _ _ => rfl)
  simp [decideParity, hlo]

/-! ### Uniform polynomial-time `BitEmit` combinators -/

section UniformWriters

variable {A : Type} {s : A → List Bool}

private theorem counts_min {f g : A → Nat} (hf : Counts s f) (hg : Counts s g) :
    Counts s (fun x => min (f x) (g x)) :=
  (Writes.branch (hf.le hg) hf hg).eq fun x => by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, show g x ≤ f x by omega]

private theorem counts_cond {p : A → Bool} {f g : A → Nat}
    (hp : Tests s p) (hf : Counts s f) (hg : Counts s g) :
    Counts s (fun x => if p x then f x else g x) :=
  (Writes.branch hp hf hg).eq fun x => by cases hp' : p x <;> simp [hp']

private theorem count_true_eq_sum (w : List Bool) :
    w.count true = ∑ i : Fin w.length, if w[i.val] then 1 else 0 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.count_cons, ih]
    symm
    have hsum : (∑ i : Fin (b :: w).length, if (b :: w)[i.val] then 1 else 0) =
        ∑ i : Fin (w.length + 1), if (b :: w)[i.val]'(by simpa using i.isLt) then 1 else 0 := rfl
    rw [hsum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    cases b <;> simp [Nat.add_comm]

theorem counts_true {w : A → List Bool} (hw : Writes s w) :
    Counts s (fun x => (w x).count true) := by
  have hn := hw.length
  have hbit : Tests (rowInput s fun x => (w x).length) (fun z => (w z.1)[z.2.val]) := by
    refine ((hw.row _).bit (Counts.column s _)).same fun z => ?_
    simp
  exact (hn.filter (fun x i => (w x)[i.val]) hbit).same fun x => (count_true_eq_sum (w x)).symm

theorem counts_batchSize {r m : A → Nat} (hr : Counts s r) (hm : Counts s m) :
    Counts s (fun x => batchSize (r x) (m x)) :=
  counts_cond (hr.equal (Counts.constant s 0)) (Counts.constant s 0)
    ((hm.div hr).add (((Counts.constant s 0).lt (hm.mod hr)).weight (Counts.constant s 1)))
    |>.same fun x => by unfold batchSize; simp

theorem counts_roundBudget {r m t : A → Nat}
    (hr : Counts s r) (hm : Counts s m) (ht : Counts s t) :
    Counts s (fun x => roundBudget (r x) (m x) (t x)) :=
  counts_cond (ht.lt hr)
    ((hm.div hr).add ((ht.lt (hm.mod hr)).weight (Counts.constant s 1)))
    (Counts.constant s 0)
    |>.same fun x => by unfold roundBudget; simp

theorem counts_totalBudget {r m : A → Nat} (hr : Counts s r) (hm : Counts s m) :
    Counts s (fun x => totalBudget (r x) (m x)) :=
  counts_cond (hr.equal (Counts.constant s 0)) (Counts.constant s 0) hm
    |>.same fun x => by unfold totalBudget; simp

theorem counts_prefixBudget {r m t : A → Nat}
    (hr : Counts s r) (hm : Counts s m) (ht : Counts s t) :
    Counts s (fun x => prefixBudget (r x) (m x) (t x)) :=
  counts_cond (hr.equal (Counts.constant s 0)) (Counts.constant s 0)
    ((ht.mul (hm.div hr)).add (counts_min ht (hm.mod hr)))
    |>.same fun x => by unfold prefixBudget; simp

theorem writes_schedule {r m : A → Nat} (hr : Counts s r) (hm : Counts s m) :
    Writes s (fun x => encodeSchedule (schedule (r x) (m x))) := by
  have body : Writes (indexedWord s) (fun z => unary (roundBudget (r z.1) (m z.1) z.2)) :=
    (counts_roundBudget hr.liftIndex hm.liftIndex (Counts.index s)).unary
  exact (hr.unary.append (Writes.loop hr (f := fun x t => unary (roundBudget (r x) (m x) t)) body)).eq fun x => by
    simp [encodeSchedule, schedule, List.flatMap_map]

theorem counts_offset {len k j : A → Nat}
    (hl : Counts s len) (hk : Counts s k) (hj : Counts s j) :
    Counts s (fun x => offset (len x) (k x) (j x)) := by
  have hk1 := hk.add (Counts.constant s 1)
  exact (hj.mul (hl.div hk1)).add (counts_min hj (hl.mod hk1))

theorem counts_chunkLen {len k j : A → Nat}
    (hl : Counts s len) (hk : Counts s k) (hj : Counts s j) :
    Counts s (fun x => chunkLen (len x) (k x) (j x)) := by
  have hk1 := hk.add (Counts.constant s 1)
  exact ((hl.div hk1).add ((hj.lt (hl.mod hk1)).weight (Counts.constant s 1))).same fun x => by
    unfold chunkLen; simp

theorem counts_cut {lo len k j : A → Nat}
    (hlo : Counts s lo) (hl : Counts s len) (hk : Counts s k) (hj : Counts s j) :
    Counts s (fun x => cut (lo x) (len x) (k x) (j x)) :=
  hlo.add (counts_offset hl hk (hj.add (Counts.constant s 1)))

private def fitTripleStep (p : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (len, r, m) := p
  if r = 0 then (len, 0, m)
  else
    let k := batchSize r m
    ((len + k) / (k + 1), r - 1, m - k)

private def fitTripleRun (len r m : Nat) : Nat → Nat × Nat × Nat
  | 0 => (len, r, m)
  | i + 1 => fitTripleStep (fitTripleRun len r m i)

private theorem fitTripleRun_succ_left (len r m i : Nat) :
    fitTripleRun len r m (i + 1) =
      fitTripleRun (fitTripleStep (len, r, m)).1 (fitTripleStep (len, r, m)).2.1
        (fitTripleStep (len, r, m)).2.2 i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change fitTripleStep (fitTripleRun len r m (i + 1)) = _
    rw [ih]
    rfl

private theorem fitsBudget_eq_triple (len r m : Nat) :
    fitsBudget len r m = decide ((fitTripleRun len r m r).1 ≤ 1) := by
  induction r generalizing len m with
  | zero => rfl
  | succ r ih =>
    rw [fitTripleRun_succ_left]
    simp [fitTripleStep, fitsBudget, ih]

private def encodeTriple (p : Nat × Nat × Nat) : List Bool :=
  unary p.1 ++ unary p.2.1 ++ unary p.2.2

theorem tests_fitsBudget {len r m : A → Nat}
    (hl : Counts s len) (hr : Counts s r) (hm : Counts s m) :
    Tests s (fun x => fitsBudget (len x) (r x) (m x)) := by
  let v : A → Nat → List Bool := fun x i => encodeTriple (fitTripleRun (len x) (r x) (m x) i)
  have start : Writes s (fun x => v x 0) := (hl.unary.append hr.unary).append hm.unary
  let u := fun z : Rows r => v z.1 z.2.val
  have step : Writes u (fun z => v z.1 (z.2.val + 1)) := by
    let p := fun z : Rows r => fitTripleRun (len z.1) (r z.1) (m z.1) z.2.val
    have hin : Writes u (fun z => unary (p z).1 ++ (unary (p z).2.1 ++ unary (p z).2.2)) :=
      (Writes.input u).eq fun z => by simp [u, v, encodeTriple, p, List.append_assoc]
    obtain ⟨hl', rest⟩ := Writes.splitUnary hin
    obtain ⟨hr', rest2⟩ := Writes.splitUnary rest
    have hm' : Counts u (fun z => (p z).2.2) :=
      (Writes.splitUnary (w := fun _ => []) (rest2.eq fun _ => (List.append_nil _).symm)).1
    have hk := counts_batchSize hr' hm'
    have hzero := hr'.equal (Counts.constant u 0)
    have nlen := counts_cond hzero hl' ((hl'.add hk).div (hk.add (Counts.constant u 1)))
    have nr := counts_cond hzero (Counts.constant u 0) (hr'.sub (Counts.constant u 1))
    have nm := counts_cond hzero hm' (hm'.sub hk)
    exact ((nlen.unary.append nr.unary).append nm.unary).eq fun z => by
      simp only [v, fitTripleRun, fitTripleStep, encodeTriple, p, decide_eq_true_eq]
      split <;> rfl
  have hbound : ∀ x i, i < r x → (v x (i + 1)).length ≤ (v x i).length := by
    intro x i _
    rcases htr : fitTripleRun (len x) (r x) (m x) i with ⟨l0, r0, m0⟩
    simp only [v, fitTripleRun, htr, fitTripleStep, encodeTriple, List.length_append, unary_length]
    split
    · dsimp only; omega
    · have h1 := ceil_div_le l0 (batchSize r0 m0)
      dsimp only; omega
  have res := Writes.iterate hr v start step hbound
  have hfinal : Writes s (fun x => unary (fitTripleRun (len x) (r x) (m x) (r x)).1 ++
      (unary (fitTripleRun (len x) (r x) (m x) (r x)).2.1 ++
        unary (fitTripleRun (len x) (r x) (m x) (r x)).2.2)) :=
    res.eq fun x => by simp [v, encodeTriple, List.append_assoc]
  exact ((Writes.splitUnary hfinal).1.le (Counts.constant s 1)).same fun x =>
    (fitsBudget_eq_triple _ _ _).symm

theorem counts_minBudget {a r : A → Nat} (ha : Counts s a) (hr : Counts s r) :
    Counts s (fun x => minBudget (a x) (r x)) := by
  have ha1 := (ha.add (Counts.constant s 1)).row a
  have hmin := (counts_min hr ha).row a
  have hfit := tests_fitsBudget ha1 hmin (Counts.column s a)
  exact ha.filter (fun x m => !fitsBudget (a x + 1) (min (r x) (a x)) m.val) hfit.not

theorem writes_encodeState {lo len r m : A → Nat}
    (hlo : Counts s lo) (hl : Counts s len) (hr : Counts s r) (hm : Counts s m) :
    Writes s (fun x => encodeState ⟨lo x, len x, r x, m x⟩) :=
  ((hlo.unary.append hl.unary).append hr.unary).append hm.unary

theorem read_encodeState {st : A → State} (h : Writes s (fun x => encodeState (st x))) :
    Counts s (fun x => (st x).lo) ∧ Counts s (fun x => (st x).len) ∧
    Counts s (fun x => (st x).rounds) ∧ Counts s (fun x => (st x).budget) := by
  have h1 : Writes s (fun x => unary (st x).lo ++
      (unary (st x).len ++ (unary (st x).rounds ++ unary (st x).budget))) :=
    h.eq fun x => by simp [encodeState, List.append_assoc]
  obtain ⟨hlo, r1⟩ := Writes.splitUnary h1
  obtain ⟨hl, r2⟩ := Writes.splitUnary r1
  obtain ⟨hr, r3⟩ := Writes.splitUnary r2
  have hm := (Writes.splitUnary (w := fun _ => []) (r3.eq fun _ => (List.append_nil _).symm)).1
  exact ⟨hlo, hl, hr, hm⟩

theorem read_encodeState_prefix {st : A → State} {tail : A → List Bool}
    (h : Writes s (fun x => encodeState (st x) ++ tail x)) :
    Writes s (fun x => encodeState (st x)) ∧ Writes s tail := by
  have h1 : Writes s (fun x => unary (st x).lo ++
      (unary (st x).len ++ (unary (st x).rounds ++ (unary (st x).budget ++ tail x)))) :=
    h.eq fun x => by simp [encodeState, List.append_assoc]
  obtain ⟨hlo, r1⟩ := Writes.splitUnary h1
  obtain ⟨hl, r2⟩ := Writes.splitUnary r1
  obtain ⟨hr, r3⟩ := Writes.splitUnary r2
  obtain ⟨hm, ht⟩ := Writes.splitUnary r3
  exact ⟨writes_encodeState hlo hl hr hm, ht⟩

theorem writes_advance {st : A → State} {idx : A → Nat}
    (hst : Writes s (fun x => encodeState (st x))) (hi : Counts s idx) :
    Writes s (fun x => encodeState ((st x).advance (idx x))) := by
  obtain ⟨hlo, hl, hr, hm⟩ := read_encodeState hst
  have hk := counts_batchSize hr hm
  have him := counts_min hi hk
  have nst := writes_encodeState
    (hlo.add (counts_offset hl hk him))
    (counts_chunkLen hl hk him)
    (hr.sub (Counts.constant s 1))
    (hm.sub hk)
  exact (Writes.branch (hr.equal (Counts.constant s 0)) hst nst).eq fun x => by
    unfold State.advance State.batch
    simp [apply_ite encodeState]

theorem writes_step {st : A → State} {ans : A → List Bool}
    (hst : Writes s (fun x => encodeState (st x))) (ha : Writes s ans) :
    Writes s (fun x => encodeState ((st x).step (ans x))) := by
  obtain ⟨_, _, hr, hm⟩ := read_encodeState hst
  have hk := counts_batchSize hr hm
  exact writes_advance hst (counts_true (ha.take hk))

theorem counts_state_batch {st : A → State} (hst : Writes s (fun x => encodeState (st x))) :
    Counts s (fun x => (st x).batch) := by
  obtain ⟨_, _, hr, hm⟩ := read_encodeState hst
  exact counts_batchSize hr hm

theorem counts_state_cut {st : A → State} {j : A → Nat}
    (hst : Writes s (fun x => encodeState (st x))) (hj : Counts s j) :
    Counts s (fun x => (st x).cut (j x)) := by
  obtain ⟨hlo, hl, hr, hm⟩ := read_encodeState hst
  exact counts_cut hlo hl (counts_batchSize hr hm) hj

theorem writes_state_query {st : A → State} {w : A → List Bool} {j : A → Nat}
    (hst : Writes s (fun x => encodeState (st x))) (hw : Writes s w) (hj : Counts s j) :
    Writes s (fun x => thresholdQuery (w x) ((st x).cut (j x))) :=
  (counts_state_cut hst hj).unary.append hw

theorem writes_state_batch {st : A → State} {w : A → List Bool}
    (hst : Writes s (fun x => encodeState (st x))) (hw : Writes s w) :
    Writes s (fun x => (st x).encodeBatch (w x)) := by
  have hk := counts_state_batch hst
  have entry := writes_state_query hst.liftIndex hw.liftIndex (Counts.index s)
  have body := Writes.loop hk
    (f := fun x j => unary (thresholdQuery (w x) ((st x).cut j)).length ++
      thresholdQuery (w x) ((st x).cut j))
    (entry.length.unary.append entry)
  exact (hk.unary.append body).eq fun x => by
    simp [State.encodeBatch, State.queries, State.cuts, frameWords, List.flatMap_map]

theorem tests_decideParity {b : A → Bool} {st : A → State}
    (hb : Tests s b) (hst : Writes s (fun x => encodeState (st x))) :
    Tests s (fun x => decideParity (b x) (st x)) := by
  obtain ⟨hlo, _, _, _⟩ := read_encodeState hst
  exact (hb.xor ((hlo.mod (Counts.constant s 2)).equal (Counts.constant s 1))).same fun x => rfl

theorem writes_runFlat {a r m t : A → Nat} {bits : A → List Bool}
    (ha : Counts s a) (hr : Counts s r) (hm : Counts s m)
    (hb : Writes s bits) (ht : Counts s t) :
    Writes s (fun x => encodeState (runFlat (a x) (r x) (m x) (bits x) (t x))) := by
  let v : A → Nat → List Bool := fun x i => encodeState (runFlat (a x) (r x) (m x) (bits x) i)
  let cap : A → Nat := fun x => a x + r x + m x + 5
  have hcap : Counts s cap :=
    ((ha.add hr).add hm).add (Counts.constant s 5)
  have start : Writes s (fun x => v x 0) :=
    writes_encodeState (Counts.constant s 0) (ha.add (Counts.constant s 1)) hr hm
  have hbound : ∀ x i, i ≤ t x → (v x i).length ≤ cap x := by
    intro x i hi
    induction i with
    | zero =>
      simp only [v, runFlat, runTranscript, initState, encodeState_length, cap]
      omega
    | succ i ih =>
      exact (encodeState_length_step _ _).trans (ih (Nat.le_of_succ_le hi))
  refine Writes.boundedSteps ht hcap v start ?_ hbound
  intro u src idx old
  have hr' := hr.pull Sigma.fst src
  have hm' := hm.pull Sigma.fst src
  have hb' := hb.pull Sigma.fst src
  have slice := (hb'.drop (counts_prefixBudget hr' hm' idx)).take (counts_roundBudget hr' hm' idx)
  exact writes_step old slice

private theorem read_fixedTraceInput {A : Type} {s w bits : A → List Bool} {a r m : A → Nat}
    (h : Writes s (fun x => fixedTraceInput (a x) (r x) (m x) (w x) (bits x))) :
    Writes s w ∧ Counts s a ∧ Counts s r ∧ Counts s m ∧ Writes s bits := by
  have h1 : Writes s (fun x => unary (w x).length ++
      (unary (a x) ++ (unary (r x) ++ (unary (m x) ++ (w x ++ bits x))))) :=
    h.eq fun x => by simp [fixedTraceInput, fixedHeader, List.append_assoc]
  obtain ⟨hn, r1⟩ := Writes.splitUnary h1
  obtain ⟨ha, r2⟩ := Writes.splitUnary r1
  obtain ⟨hr, r3⟩ := Writes.splitUnary r2
  obtain ⟨hm, tail⟩ := Writes.splitUnary r3
  exact ⟨(tail.take hn).eq fun _ => List.take_left, ha, hr, hm,
    (tail.drop hn).eq fun _ => List.drop_append_length⟩

theorem schedule_writer :
    Writes (fun p : Nat × Nat => pairInput p.1 p.2)
      (fun p => encodeSchedule (schedule p.1 p.2)) := by
  obtain ⟨hr, r1⟩ := Writes.splitUnary (Writes.input fun p : Nat × Nat => pairInput p.1 p.2)
  have hm := (Writes.splitUnary (w := fun _ => []) (r1.eq fun _ => (List.append_nil _).symm)).1
  exact writes_schedule hr hm

theorem minBudget_writer :
    Counts (fun p : Nat × Nat => pairInput p.1 p.2) (fun p => minBudget p.1 p.2) := by
  obtain ⟨ha, r1⟩ := Writes.splitUnary (Writes.input fun p : Nat × Nat => pairInput p.1 p.2)
  have hr := (Writes.splitUnary (w := fun _ => []) (r1.eq fun _ => (List.append_nil _).symm)).1
  exact counts_minBudget ha hr

theorem fitsBudget_writer :
    Tests (fun p : Nat × Nat × Nat => unary p.1 ++ unary p.2.1 ++ unary p.2.2)
      (fun p => fitsBudget p.1 p.2.1 p.2.2) := by
  have h0 : Writes (fun p : Nat × Nat × Nat => unary p.1 ++ unary p.2.1 ++ unary p.2.2)
      (fun p => unary p.1 ++ (unary p.2.1 ++ unary p.2.2)) :=
    (Writes.input _).eq fun _ => List.append_assoc _ _ _
  obtain ⟨hl, r1⟩ := Writes.splitUnary h0
  obtain ⟨hr, r2⟩ := Writes.splitUnary r1
  have hm := (Writes.splitUnary (w := fun _ => []) (r2.eq fun _ => (List.append_nil _).symm)).1
  exact tests_fitsBudget hl hr hm

theorem cut_writer :
    Counts (fun q : Nat × Nat × Nat × Nat => cutInput q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q => cut q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have h0 : Writes (fun q : Nat × Nat × Nat × Nat => cutInput q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q => unary q.1 ++ (unary q.2.1 ++ (unary q.2.2.1 ++ unary q.2.2.2))) :=
    (Writes.input _).eq fun _ => by simp [cutInput, List.append_assoc]
  obtain ⟨hlo, r1⟩ := Writes.splitUnary h0
  obtain ⟨hl, r2⟩ := Writes.splitUnary r1
  obtain ⟨hk, r3⟩ := Writes.splitUnary r2
  have hj := (Writes.splitUnary (w := fun _ => []) (r3.eq fun _ => (List.append_nil _).symm)).1
  exact counts_cut hlo hl hk hj

theorem step_writer :
    Writes (fun p : State × List Bool => stepInput p.1 p.2)
      (fun p => encodeState (p.1.step p.2)) := by
  obtain ⟨hst, hans⟩ := read_encodeState_prefix
    (Writes.input fun p : State × List Bool => stepInput p.1 p.2)
  exact writes_step hst hans

theorem fixed_state_writer :
    Writes
      (fun p : (Nat × Nat × Nat × Nat) × List Bool × List Bool =>
        fixedRoundInput p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (fun p => encodeState (runFlat p.1.1 p.1.2.1 p.1.2.2.1 p.2.2 p.1.2.2.2)) := by
  obtain ⟨ht, rest⟩ := Writes.splitUnary
    (Writes.input fun p : (Nat × Nat × Nat × Nat) × List Bool × List Bool =>
      fixedRoundInput p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
  obtain ⟨_, ha, hr, hm, hb⟩ := read_fixedTraceInput rest
  exact writes_runFlat ha hr hm hb ht

theorem fixed_round_batch_writer :
    Writes
      (fun p : (Nat × Nat × Nat × Nat) × List Bool × List Bool =>
        fixedRoundInput p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (fun p => (runFlat p.1.1 p.1.2.1 p.1.2.2.1 p.2.2 p.1.2.2.2).encodeBatch p.2.1) := by
  obtain ⟨ht, rest⟩ := Writes.splitUnary
    (Writes.input fun p : (Nat × Nat × Nat × Nat) × List Bool × List Bool =>
      fixedRoundInput p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
  obtain ⟨hw, ha, hr, hm, hb⟩ := read_fixedTraceInput rest
  exact writes_state_batch (writes_runFlat ha hr hm hb ht) hw

theorem fixed_slot_query_writer :
    Writes
      (fun p : (Nat × Nat × Nat × Nat × Nat) × List Bool × List Bool =>
        fixedSlotInput p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2)
      (fun p =>
        thresholdQuery p.2.1
          ((runFlat p.1.1 p.1.2.1 p.1.2.2.1 p.2.2 p.1.2.2.2.1).cut p.1.2.2.2.2)) := by
  obtain ⟨hj, r1⟩ := Writes.splitUnary
    (Writes.input fun p : (Nat × Nat × Nat × Nat × Nat) × List Bool × List Bool =>
      fixedSlotInput p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2)
  obtain ⟨ht, rest⟩ := Writes.splitUnary r1
  obtain ⟨hw, ha, hr, hm, hb⟩ := read_fixedTraceInput rest
  exact writes_state_query (writes_runFlat ha hr hm hb ht) hw hj

theorem fixed_trace_parity_writer {X : Type} {inp : X → List Bool} {D : X → Program}
    (M : Uniform inp D) :
    Tests
      (fun p : (Nat × Nat × Nat) × X × List Bool =>
        fixedTraceInput p.1.1 p.1.2.1 p.1.2.2 (inp p.2.1) p.2.2)
      (fun p =>
        decideParity (D p.2.1).bottom
          (runFlat p.1.1 p.1.2.1 p.1.2.2 p.2.2 p.1.2.1)) := by
  obtain ⟨hw, ha, hr, hm, hb⟩ := read_fixedTraceInput
    (Writes.input fun p : (Nat × Nat × Nat) × X × List Bool =>
      fixedTraceInput p.1.1 p.1.2.1 p.1.2.2 (inp p.2.1) p.2.2)
  have hbot := M.bottom (fun p : (Nat × Nat × Nat) × X × List Bool => p.2.1) hw
  exact tests_decideParity hbot (writes_runFlat ha hr hm hb hr)

theorem fixed_instance_parity_writer {X : Type} {inp : X → List Bool} {D : X → Program}
    {a r m : X → Nat}
    (M : Uniform inp D) (ha : Counts inp a) (hr : Counts inp r) (hm : Counts inp m) :
    Tests
      (fun p : X × List Bool => frame (inp p.1) p.2)
      (fun p => decideParity (D p.1).bottom (runFlat (a p.1) (r p.1) (m p.1) p.2 (r p.1))) := by
  obtain ⟨hw, hb⟩ := read_frame
    (s := fun p : X × List Bool => frame (inp p.1) p.2)
    (w := fun p : X × List Bool => inp p.1) (r := fun p : X × List Bool => p.2) (Writes.input _)
  have ha' := ha.pull Prod.fst hw
  have hr' := hr.pull Prod.fst hw
  have hm' := hm.pull Prod.fst hw
  exact tests_decideParity (M.bottom Prod.fst hw) (writes_runFlat ha' hr' hm' hb hr')

theorem fixed_instance_slot_query_writer {X : Type} {inp : X → List Bool}
    {a r m : X → Nat} (ha : Counts inp a) (hr : Counts inp r) (hm : Counts inp m) :
    Writes
      (fun p : (Nat × Nat) × X × List Bool =>
        unary p.1.2 ++ unary p.1.1 ++ frame (inp p.2.1) p.2.2)
      (fun p =>
        thresholdQuery (inp p.2.1)
          ((runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1.1).cut p.1.2)) := by
  let P1 := (Nat × Nat) × X × List Bool
  let S := fun p : P1 => unary p.1.2 ++ unary p.1.1 ++ frame (inp p.2.1) p.2.2
  have h0 : Writes S (fun p => unary p.1.2 ++ (unary p.1.1 ++ frame (inp p.2.1) p.2.2)) :=
    (Writes.input S).eq fun _ => List.append_assoc _ _ _
  obtain ⟨hj, r1⟩ := Writes.splitUnary h0
  obtain ⟨ht, rest⟩ := Writes.splitUnary r1
  obtain ⟨hw, hb⟩ := read_frame (w := fun p : P1 => inp p.2.1) (r := fun p : P1 => p.2.2) rest
  exact writes_state_query
    (writes_runFlat (ha.pull (fun p : P1 => p.2.1) hw) (hr.pull (fun p : P1 => p.2.1) hw)
      (hm.pull (fun p : P1 => p.2.1) hw) hb ht) hw hj

theorem fixed_instance_round_batch_writer {X : Type} {inp : X → List Bool}
    {a r m : X → Nat} (ha : Counts inp a) (hr : Counts inp r) (hm : Counts inp m) :
    Writes
      (fun p : Nat × X × List Bool => unary p.1 ++ frame (inp p.2.1) p.2.2)
      (fun p =>
        (runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1).encodeBatch (inp p.2.1)) := by
  let P2 := Nat × X × List Bool
  let S := fun p : P2 => unary p.1 ++ frame (inp p.2.1) p.2.2
  obtain ⟨ht, rest⟩ := Writes.splitUnary (Writes.input S)
  obtain ⟨hw, hb⟩ := read_frame (w := fun p : P2 => inp p.2.1) (r := fun p : P2 => p.2.2) rest
  exact writes_state_batch
    (writes_runFlat (ha.pull (fun p : P2 => p.2.1) hw) (hr.pull (fun p : P2 => p.2.1) hw)
      (hm.pull (fun p : P2 => p.2.1) hw) hb ht) hw

private theorem read_traceInput {B : Type} {src w bits : B → List Bool} {a r m : B → Nat}
    (h : Writes src (fun x => traceInput (w x) (a x) (r x) (m x) (bits x))) :
    Writes src w ∧ Counts src a ∧ Counts src r ∧ Counts src m ∧ Writes src bits := by
  obtain ⟨hw, tail⟩ := read_frame (w := w)
    (r := fun x => unary (a x) ++ unary (r x) ++ unary (m x) ++ bits x) h
  have h1 : Writes src (fun x => unary (a x) ++ (unary (r x) ++ (unary (m x) ++ bits x))) :=
    tail.eq fun _ => by simp [List.append_assoc]
  obtain ⟨ha, r1⟩ := Writes.splitUnary h1
  obtain ⟨hr, r2⟩ := Writes.splitUnary r1
  obtain ⟨hm, hb⟩ := Writes.splitUnary r2
  exact ⟨hw, ha, hr, hm, hb⟩

theorem slot_query_writer :
    Writes
      (fun p : List Bool × Nat × Nat × Nat × List Bool × Nat × Nat =>
        slotInput p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (fun p =>
        thresholdQuery p.1
          ((runFlat p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1).cut p.2.2.2.2.2.2)) := by
  let S := fun p : List Bool × Nat × Nat × Nat × List Bool × Nat × Nat =>
    slotInput p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  have h0 : Writes S (fun p => unary p.2.2.2.2.2.2 ++
      (unary p.2.2.2.2.2.1 ++ traceInput p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1)) :=
    (Writes.input S).eq fun _ => by simp [S, slotInput, List.append_assoc]
  obtain ⟨hj, r1⟩ := Writes.splitUnary h0
  obtain ⟨ht, r2⟩ := Writes.splitUnary r1
  obtain ⟨hw, ha, hr, hm, hb⟩ := read_traceInput r2
  exact writes_state_query (writes_runFlat ha hr hm hb ht) hw hj

theorem round_batch_writer :
    Writes
      (fun p : List Bool × Nat × Nat × Nat × List Bool × Nat =>
        roundInput p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (fun p =>
        (runFlat p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).encodeBatch p.1) := by
  let S := fun p : List Bool × Nat × Nat × Nat × List Bool × Nat =>
    roundInput p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  obtain ⟨ht, r2⟩ := Writes.splitUnary (Writes.input S)
  obtain ⟨hw, ha, hr, hm, hb⟩ := read_traceInput r2
  exact writes_state_batch (writes_runFlat ha hr hm hb ht) hw

theorem trace_parity_writer {X : Type} {inp : X → List Bool} {D : X → Program}
    (M : Uniform inp D) :
    Tests
      (fun p : X × Nat × Nat × Nat × List Bool =>
        traceInput (inp p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (fun p =>
        decideParity (D p.1).bottom
          (runFlat p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.2.2.1)) := by
  let S := fun p : X × Nat × Nat × Nat × List Bool =>
    traceInput (inp p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  obtain ⟨hw, ha, hr, hm, hb⟩ := read_traceInput (Writes.input S)
  exact tests_decideParity (M.bottom Prod.fst hw) (writes_runFlat ha hr hm hb hr)

end UniformWriters

/-! ### End-to-end Q1 uniform generation theorems -/

private theorem reaches_iff_le {d : Program} {v c : Nat}
    (hr : IsRank d.graph d.output d.system v) : d.reaches c ↔ c ≤ v := by
  refine ⟨hr.2 c, fun hc => ?_⟩
  obtain ⟨_, _, levels⟩ := rank_levels hr
  have level := levels ⟨c, Nat.lt_succ_of_le hc⟩
  exact rank_monotone level.2.1 level.2.2.1

/-- Under polynomial rank and budget bounds, the balanced batch schedule,
overflow-free round-by-round query generator, full-batch generator, state-update
step, and final parity evaluator are all uniformly polynomial-time computable
(`BitEmit`), and together with a single fixed NP threshold oracle `O` they
realize the explicit constructive plan `buildPlan` and decide `(D x).answer`
exactly using `r x` rounds and `totalBudget (r x) (m x) ≤ m x` queries. -/
theorem uniform_balanced_plan {A : Type} {inp : A → List Bool} {D : A → Program}
    {a r m : A → Nat}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (ha : Counts inp a) (hr : Counts inp r) (hm : Counts inp m)
    (hcap : ∀ x, a x + 1 ≤ balancedCapacity (r x) (m x)) :
    Counts inp (fun x => minBudget (a x) (r x)) ∧
    Writes inp (fun x => encodeSchedule (schedule (r x) (m x))) ∧
    Writes (fun p : (Nat × Nat) × A × List Bool =>
        unary p.1.2 ++ unary p.1.1 ++ frame (inp p.2.1) p.2.2)
      (fun p => thresholdQuery (inp p.2.1)
        ((runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1.1).cut p.1.2)) ∧
    Writes (fun p : Nat × A × List Bool => unary p.1 ++ frame (inp p.2.1) p.2.2)
      (fun p => (runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1).encodeBatch (inp p.2.1)) ∧
    Tests (fun p : A × List Bool => frame (inp p.1) p.2)
      (fun p => decideParity (D p.1).bottom (runFlat (a p.1) (r p.1) (m p.1) p.2 (r p.1))) ∧
    ∃ O, InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      ∀ x,
        (schedule (r x) (m x)).length = r x ∧
        (schedule (r x) (m x)).sum = totalBudget (r x) (m x) ∧
        totalBudget (r x) (m x) ≤ m x ∧
        ((schedule (r x) (m x)).map (· + 1)).prod = balancedCapacity (r x) (m x) ∧
        RankCutPlan.realizes (canonicalCut (a x)) ∧
        (∀ (t : Fin (r x)) (j : Fin (roundBudget (r x) (m x) t.val)) (bits : List Bool),
          (runFlat (a x) (r x) (m x) bits t.val).cut j.val ≤ a x + 1) ∧
        ∀ v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
          let reply := RankCutPlan.reply O (inp x)
          let full := oracleTranscriptFlat (a x) (r x) (m x) reply
          (D x).answer = RankCutPlan.eval (canonicalCut (a x)) reply
            (buildPlan (a x) (r x) (m x) (D x).bottom) ∧
          (D x).answer = decideParity (D x).bottom
            (runFlat (a x) (r x) (m x) (List.ofFn full) (r x)) ∧
          ∀ t : Fin (r x),
            (runFlat (a x) (r x) (m x) (List.ofFn (oraclePast (a x) (r x) (m x) reply t.val)) t.val).cuts =
              (run reply t.val (initState (a x) (r x) (m x))).cuts := by
  obtain ⟨O, hnp, hO⟩ := RankCutPlan.thresholds M valid
  refine ⟨counts_minBudget ha hr, writes_schedule hr hm,
    fixed_instance_slot_query_writer ha hr hm,
    fixed_instance_round_batch_writer ha hr hm,
    fixed_instance_parity_writer M ha hr hm,
    O, hnp, hO, fun x => ?_⟩
  refine ⟨schedule_length _ _, schedule_sum _ _, ?_, schedule_product _ _,
    canonicalCut_realizes _, ?_, fun v hrank hv => ?_⟩
  · unfold totalBudget; split <;> omega
  · intro t j bits
    exact runTranscript_cuts_bounded _ t.isLt j.isLt
  · let reply := RankCutPlan.reply O (inp x)
    have hrep (c : Nat) (_ : c ≤ a x + 1) : reply c = decide (c ≤ v) := by
      unfold reply RankCutPlan.reply BitOracleTime.characteristic
      exact decide_eq_decide.mpr ((hO x c).trans (reaches_iff_le hrank))
    obtain ⟨hlo, _⟩ := run_exact reply hv (hcap x) hrep
    have hans : (D x).answer = Bool.xor (D x).bottom (v % 2 == 1) :=
      rank_output (valid x) hrank
    have hev : RankCutPlan.eval (canonicalCut (a x)) reply
        (buildPlan (a x) (r x) (m x) (D x).bottom) = (D x).answer := by
      rw [buildPlan_eval, decideParity, hlo, hans]
    refine ⟨hev.symm, ?_, fun t => ?_⟩
    · rw [runFlat_full_eq, decideParity, hlo, hans]
    · rw [runFlat_past_eq _ _ _ _ (Nat.le_of_lt t.isLt)]

/-- Specialization of `uniform_balanced_plan` to the exact minimum Q1 query
budget `m_r^*(x) = minBudget (a x) (r x)`, requiring only `a` and `r` to be
uniformly polynomial-time computable in unary. -/
theorem uniform_optimal_balanced_plan {A : Type} {inp : A → List Bool} {D : A → Program}
    {a r : A → Nat}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (ha : Counts inp a) (hr : Counts inp r)
    (hpos : ∀ x, a x = 0 ∨ 0 < r x) :
    let m := fun x => minBudget (a x) (r x)
    (∀ x, m x ≤ a x ∧ a x + 1 ≤ balancedCapacity (r x) (m x) ∧
      ∀ k, k < m x → balancedCapacity (r x) k < a x + 1) ∧
    Writes inp (fun x => encodeSchedule (schedule (r x) (m x))) ∧
    Writes (fun p : (Nat × Nat) × A × List Bool =>
        unary p.1.2 ++ unary p.1.1 ++ frame (inp p.2.1) p.2.2)
      (fun p => thresholdQuery (inp p.2.1)
        ((runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1.1).cut p.1.2)) ∧
    Writes (fun p : Nat × A × List Bool => unary p.1 ++ frame (inp p.2.1) p.2.2)
      (fun p => (runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1).encodeBatch (inp p.2.1)) ∧
    Tests (fun p : A × List Bool => frame (inp p.1) p.2)
      (fun p => decideParity (D p.1).bottom (runFlat (a p.1) (r p.1) (m p.1) p.2 (r p.1))) ∧
    ∃ O, InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        let reply := RankCutPlan.reply O (inp x)
        (D x).answer = RankCutPlan.eval (canonicalCut (a x)) reply
          (buildPlan (a x) (r x) (m x) (D x).bottom) ∧
        (D x).answer = decideParity (D x).bottom
          (runFlat (a x) (r x) (m x) (List.ofFn (oracleTranscriptFlat (a x) (r x) (m x) reply)) (r x)) := by
  let m := fun x => minBudget (a x) (r x)
  have hm : Counts inp m := counts_minBudget ha hr
  have hspec (x : A) := minBudget_spec (hpos x)
  obtain ⟨_, hsched, hslot, hbatch, hpar, O, hnp, hO, hrun⟩ :=
    uniform_balanced_plan M valid ha hr hm (fun x => (hspec x).1)
  refine ⟨fun x => ⟨minBudget_le _ _, (hspec x).1, (hspec x).2⟩,
    hsched, hslot, hbatch, hpar, O, hnp, hO, fun x v hrk hv => ?_⟩
  obtain ⟨h1, h2, _⟩ := (hrun x).2.2.2.2.2.2 v hrk hv
  exact ⟨h1, h2⟩

end NPOracle.RankPlanGen

