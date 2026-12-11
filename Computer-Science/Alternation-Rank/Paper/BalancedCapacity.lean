import Paper.ClassicalQuery
import Theoretical.Machines.Core.FiniteMaximum

namespace NPOracle

private def scheduleProduct (xs : List Nat) : Nat := (xs.map (· + 1)).prod

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y xs => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem perm_prod {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y xs => simp [Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem scheduleProduct_pos (xs : List Nat) : 0 < scheduleProduct xs := by
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  omega

private theorem scheduleProduct_bounded (m : Nat) (xs : List Nat) (h : xs.sum ≤ m) :
    scheduleProduct xs ≤ (m + 1) ^ xs.length := by
  induction xs with
  | nil => simp [scheduleProduct]
  | cons x xs ih =>
    have hsum : x + xs.sum ≤ m := h
    simp only [scheduleProduct, List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm ((m + 1) ^ xs.length)]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem reallocate (x y : Nat) (h : x + 2 ≤ y) :
    (x + 1) * (y + 1) < (x + 2) * y := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  rw [show 2 * y = y + y by omega]
  omega

private theorem pair_extract {xs : List Nat} {x y : Nat} (hx : x ∈ xs)
    (hy : y ∈ xs) (hne : x ≠ y) : ∃ zs, xs.Perm (x :: y :: zs) := by
  have hperm := List.perm_cons_erase hx
  have hy' : y ∈ xs.erase x := (List.mem_cons.mp (hperm.mem_iff.mp hy)).resolve_left (Ne.symm hne)
  exact ⟨(xs.erase x).erase y, hperm.trans ((List.perm_cons_erase hy').cons x)⟩

private theorem balanced_product_of_shape (t : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x = t ∨ x = t + 1) :
    let extra := xs.sum - xs.length * t
    xs.length * t ≤ xs.sum ∧ extra ≤ xs.length ∧
      scheduleProduct xs = (t + 1) ^ (xs.length - extra) * (t + 2) ^ extra := by
  induction xs with
  | nil => simp [scheduleProduct]
  | cons x xs ih =>
    obtain ⟨hlo, hhi, hp⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul, scheduleProduct,
      List.map_cons, List.prod_cons] at *
    rcases h x List.mem_cons_self with he | he
    · subst x
      have hsub : t + xs.sum - (xs.length * t + t) = xs.sum - xs.length * t := by omega
      rw [hsub, show xs.length + 1 - (xs.sum - xs.length * t) =
        xs.length - (xs.sum - xs.length * t) + 1 by omega]
      refine ⟨by omega, by omega, ?_⟩
      let a := xs.length - (xs.sum - xs.length * t)
      let b := xs.sum - xs.length * t
      rw [← Nat.succ_mul]
      change (t + 1) * scheduleProduct xs = (t + 1) ^ (a + 1) * (t + 2) ^ b
      rw [show scheduleProduct xs = (t + 1) ^ a * (t + 2) ^ b from hp,
        Nat.pow_succ (t + 1) a]
      rw [← Nat.mul_assoc, Nat.mul_comm (t + 1) ((t + 1) ^ a)]
    · subst x
      have hsub : t + 1 + xs.sum - (xs.length * t + t) = xs.sum - xs.length * t + 1 := by omega
      rw [hsub, show xs.length + 1 - (xs.sum - xs.length * t + 1) =
        xs.length - (xs.sum - xs.length * t) by omega]
      refine ⟨by omega, by omega, ?_⟩
      let a := xs.length - (xs.sum - xs.length * t)
      let b := xs.sum - xs.length * t
      rw [← Nat.succ_mul]
      change (t + 2) * scheduleProduct xs = (t + 1) ^ a * (t + 2) ^ (b + 1)
      rw [show scheduleProduct xs = (t + 1) ^ a * (t + 2) ^ b from hp,
        Nat.pow_succ (t + 2) b]
      rw [Nat.mul_comm (t + 2), Nat.mul_assoc]

private theorem make_full {r m : Nat} (hr : 0 < r) (xs : List Nat) (hlen : xs.length = r)
    (h : xs.sum ≤ m) :
    ∃ ys : List Nat, ys.length = r ∧ ys.sum = m ∧ scheduleProduct xs ≤ scheduleProduct ys := by
  cases xs with
  | nil => simp at hlen; omega
  | cons x xs =>
    let y := x + (m - (x :: xs).sum)
    refine ⟨y :: xs, hlen, ?_, ?_⟩
    · change x + (m - (x + xs.sum)) + xs.sum = m
      change x + xs.sum ≤ m at h
      omega
    · apply Nat.mul_le_mul_right
      change x + 1 ≤ y + 1
      omega

private theorem list_sum_cap (xs : List Nat) (k : Nat) (h : ∀ x ∈ xs, x ≤ k) :
    xs.sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem balanced_capacity_exact (r m l : Nat) :
    BatchCapacity r m l ↔ l ≤ balancedCapacity r m := by
  by_cases hz : r = 0
  · subst r
    simp only [balancedCapacity, ite_true, BatchCapacity]
    constructor
    · rintro ⟨xs, h, _, hp⟩
      cases xs with
      | nil => exact hp
      | cons x xs => simp at h
    · intro h
      exact ⟨[], rfl, Nat.zero_le _, h⟩
  have hr : 0 < r := by omega
  let P := fun k => ∃ xs : List Nat, xs.length = r ∧ xs.sum = m ∧ scheduleProduct xs = k
  let zs := m :: List.replicate (r - 1) 0
  have hzl : zs.length = r := by simp [zs]; omega
  have hzs : zs.sum = m := by simp [zs]
  have hzbound := scheduleProduct_bounded m zs (Nat.le_of_eq hzs)
  obtain ⟨best, ⟨xs, hl, hsum, hprod⟩, _, hmax⟩ :=
    largestBelow P ((m + 1) ^ r) (scheduleProduct zs)
      (hzl ▸ hzbound) ⟨zs, hzl, hzs, rfl⟩
  have hxne : xs ≠ [] := by
    intro he
    rw [he] at hl
    simp at hl
    omega
  obtain ⟨t, ht⟩ : ∃ t, xs.min? = some t := by
    cases h : xs.min? with
    | none => exact False.elim (hxne (List.min?_eq_none_iff.mp h))
    | some t => exact ⟨t, rfl⟩
  obtain ⟨hmem, hmin⟩ := List.min?_eq_some_iff.mp ht
  have hbalanced : ∀ x ∈ xs, x = t ∨ x = t + 1 := by
    intro x hx
    apply Classical.byContradiction
    intro hne
    have hn₁ : x ≠ t := fun he => hne (.inl he)
    have hn₂ : x ≠ t + 1 := fun he => hne (.inr he)
    have hlt := hmin x hx
    have hgap : t + 2 ≤ x := by omega
    obtain ⟨tail, hp⟩ := pair_extract hmem hx (by omega)
    let ys := (t + 1) :: (x - 1) :: tail
    have hyl : ys.length = r := hp.length_eq.symm.trans hl
    have hy : ys.sum = m := by
      have hs := perm_sum hp
      simp only [List.sum_cons] at hs
      change t + 1 + (x - 1 + tail.sum) = m
      omega
    have hup := hmax (scheduleProduct ys) ⟨ys, hyl, hy, rfl⟩
      (hyl ▸ scheduleProduct_bounded m ys (Nat.le_of_eq hy))
    have hperm := perm_prod (hp.map (· + 1))
    have hq : scheduleProduct xs = (t + 1) * (x + 1) * scheduleProduct tail := by
      simpa [scheduleProduct, Nat.mul_assoc] using hperm
    have hq' : scheduleProduct ys = (t + 2) * x * scheduleProduct tail := by
      have he : x - 1 + 1 = x := by omega
      simp [scheduleProduct, ys, he, Nat.mul_assoc]
    have hbetter := Nat.mul_lt_mul_of_pos_right (reallocate t x hgap) (scheduleProduct_pos tail)
    rw [← hq, ← hq'] at hbetter
    omega
  obtain ⟨hlo, _, hex⟩ := balanced_product_of_shape t xs hbalanced
  let extra := m - r * t
  have extralt : extra < r := by
    let tail := xs.erase t
    have hp := List.perm_cons_erase hmem
    have hl' : tail.length + 1 = r := hp.length_eq.symm.trans hl
    have hs : t + tail.sum = m := (perm_sum hp).symm.trans hsum
    have hb := list_sum_cap tail (t + 1) (fun x hx => by
      have hw := hbalanced x (hp.mem_iff.mpr (List.mem_cons_of_mem _ hx))
      omega)
    simp only [Nat.mul_add, Nat.mul_one] at hb
    have hrt : r * t = tail.length * t + t := by rw [← hl', Nat.succ_mul]
    dsimp [extra]
    omega
  have hm : m = r * t + extra := by
    rw [hl, hsum] at hlo
    dsimp [extra]
    omega
  have hdiv : m / r = t := by
    conv => lhs; rw [hm, Nat.mul_add_div hr, Nat.div_eq_of_lt extralt, Nat.add_zero]
  have hmod : m % r = extra := by
    conv => lhs; rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt extralt]
  have hbest : best = balancedCapacity r m := by
    rw [← hprod, balancedCapacity, ite_eq_right hz, hdiv, hmod, hex, hl, hsum]
  constructor
  · rintro ⟨ys, hl', hs', hp'⟩
    obtain ⟨zs, hzlen, hzsum, hzprod⟩ := make_full hr ys hl' hs'
    have hstar := hmax (scheduleProduct zs) ⟨zs, hzlen, hzsum, rfl⟩
      (hzlen ▸ scheduleProduct_bounded _ _ (Nat.le_of_eq hzsum))
    exact hbest ▸ Nat.le_trans hp' (Nat.le_trans hzprod hstar)
  · intro h
    refine ⟨xs, hl, Nat.le_of_eq hsum, ?_⟩
    change l ≤ scheduleProduct xs
    rwa [hprod, hbest]

theorem exact_round_balanced (r m l : Nat) :
    ExactIntervalSearch r m l ↔ l ≤ balancedCapacity r m :=
  (exact_round_capacity r m l).trans (balanced_capacity_exact r m l)

end NPOracle
