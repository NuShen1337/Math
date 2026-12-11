import Theoretical.Rank.RankQueries
import Paper.BalancedCapacity

namespace NPOracle

theorem balancedCapacity_pos (r m : Nat) : 0 < balancedCapacity r m :=
  (exact_round_balanced r m 1).mp (.stop (Nat.le_refl _))

theorem balancedCapacity_prepend (r m k : Nat) :
    (k + 1) * balancedCapacity r m ≤ balancedCapacity (r + 1) (k + m) := by
  obtain ⟨xs, hlen, hsum, hcap⟩ :=
    (balanced_capacity_exact r m (balancedCapacity r m)).mpr (Nat.le_refl _)
  apply (balanced_capacity_exact _ _ _).mp
  refine ⟨k :: xs, by simp [hlen], Nat.add_le_add_left hsum k, ?_⟩
  exact Nat.mul_le_mul_left _ hcap

namespace MonotoneBatchPlan

variable {X : Type} {le : X → X → Prop}

def code : {r m : Nat} → MonotoneBatchPlan X le r m → X → Nat
  | _, _, .stop _, _ => 0
  | _, _, .batch (r := r) (m := m) qs next, x =>
    let answers := qs.map fun q => q.answer x
    balancedCapacity r m * yesCount answers + code (next answers) x

theorem yesCount_le (qs : List Bool) : yesCount qs ≤ qs.length := List.count_le_length ..

theorem code_bounded {r m : Nat} (p : MonotoneBatchPlan X le r m) (x : X) :
    p.code x < balancedCapacity r m := by
  induction p with
  | @stop r m _ => exact balancedCapacity_pos r m
  | @batch r m qs next ih =>
    let w := qs.map fun q => q.answer x
    let cap := balancedCapacity r m
    have hn : yesCount w ≤ qs.length := by simpa [w] using yesCount_le w
    have hs : (next w).code x < cap := ih w
    have hm := Nat.mul_le_mul_left cap hn
    have ht := balancedCapacity_prepend r m qs.length
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm qs.length] at ht
    change cap * qs.length + cap ≤ _ at ht
    change cap * yesCount w + (next w).code x < _
    omega

theorem code_ordered {r m : Nat} (p : MonotoneBatchPlan X le r m)
    (x y : X) (h : le x y) :
    p.code x ≤ p.code y ∧ (p.code x = p.code y → p.eval x = p.eval y) := by
  induction p with
  | stop b => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | @batch r m qs next ih =>
    let U := qs.map fun q => q.answer x
    let V := qs.map fun q => q.answer y
    let cap := balancedCapacity r m
    have ⟨hn, he⟩ := yesCount_compare (qs.map MonotoneTest.answer) x y (by
      intro q hq
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
      exact t.preserves x y h)
    simp only [List.map_map, Function.comp_def] at hn he
    change yesCount U ≤ yesCount V at hn
    change (yesCount U = yesCount V → U = V) at he
    by_cases heq : yesCount U = yesCount V
    · have hUV := he heq
      obtain ⟨hmono, hsame⟩ := ih U
      change cap * yesCount U + (next U).code x ≤ cap * yesCount V + (next V).code y ∧
        (cap * yesCount U + (next U).code x = cap * yesCount V + (next V).code y →
          (next U).eval x = (next V).eval y)
      rw [← hUV]
      exact ⟨Nat.add_le_add_left hmono _, fun heq => hsame (Nat.add_left_cancel heq)⟩
    · have hx := code_bounded (next U) x
      have hm : cap * (yesCount U + 1) ≤ cap * yesCount V :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      have hstrict : cap * yesCount U + (next U).code x <
          cap * yesCount V + (next V).code y := by omega
      exact ⟨Nat.le_of_lt hstrict, fun heq => False.elim ((Nat.ne_of_lt hstrict) heq)⟩

def raiseBudget {r m : Nat} (p : MonotoneBatchPlan X le r m) (b : Nat) (h : m ≤ b) :
    MonotoneBatchPlan X le r b :=
  match p with
  | .stop x => .stop x
  | .batch (m := m) qs next =>
    have hb : b = qs.length + (b - qs.length) := by omega
    hb.symm ▸ .batch qs (fun w => raiseBudget (next w) (b - qs.length) (by omega))

theorem eval_cast_budget {r m m' : Nat} (h : m = m') (p : MonotoneBatchPlan X le r m) (x : X) :
    eval (h ▸ p) x = p.eval x := by
  subst m'
  rfl

theorem eval_raiseBudget {r m : Nat} (p : MonotoneBatchPlan X le r m) (b : Nat) (h : m ≤ b)
    (x : X) : (p.raiseBudget b h).eval x = p.eval x := by
  induction p generalizing b with
  | stop => rfl
  | @batch r m qs next ih =>
    simp only [raiseBudget, eval_cast_budget, eval]
    exact ih _ _ _

end MonotoneBatchPlan

private def capacityOf (alloc : List Nat) : Nat := (alloc.map (· + 1)).prod

private theorem capacityOf_pos (xs : List Nat) : 0 < capacityOf xs := by
  induction xs with
  | nil => decide
  | cons k xs ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem count_initial_answers (k j : Nat) :
    yesCount ((List.finRange k).map fun i => decide (i.val + 1 ≤ j)) = min k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    cases j with
    | zero =>
      simp [yesCount, List.finRange_succ, Function.comp_def, List.map_const', List.count_replicate]
    | succ j =>
      unfold yesCount at ih ⊢
      simp [List.finRange_succ, Function.comp_def, ih, Nat.succ_min_succ]

private def rankCuts {X : Type} {le : X → X → Prop} (rank : X → Nat)
    (hr : ∀ x y, le x y → rank x ≤ rank y) (lo cap k : Nat) :
    List (MonotoneTest X le) :=
  (List.finRange k).map fun i =>
    { answer := fun x => decide (lo + cap * (i.val + 1) ≤ rank x)
      preserves := fun x y hxy hx => decide_eq_true (Nat.le_trans (of_decide_eq_true hx) (hr x y hxy)) }

private theorem rankCuts_count {X : Type} {le : X → X → Prop} (rank : X → Nat)
    (hr : ∀ x y, le x y → rank x ≤ rank y) (lo cap k : Nat) (x : X)
    (hcap : 0 < cap) (hlo : lo ≤ rank x) (hhi : rank x < lo + cap * (k + 1)) :
    yesCount ((rankCuts rank hr lo cap k).map fun q => q.answer x) = (rank x - lo) / cap := by
  let j := (rank x - lo) / cap
  have hj : j ≤ k := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hcap).mpr
    rw [Nat.mul_comm]
    change rank x - lo < cap * (k + 1)
    omega
  have he : (fun i : Fin k => decide (lo + cap * (i.val + 1) ≤ rank x)) =
      (fun i : Fin k => decide (i.val + 1 ≤ j)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    dsimp [j]
    rw [Nat.le_div_iff_mul_le hcap, Nat.mul_comm (i.val + 1)]
    omega
  simp only [rankCuts, List.map_map, Function.comp_def]
  rw [he, count_initial_answers, Nat.min_eq_right hj]

private theorem scheduled_search {X : Type} {le : X → X → Prop} (rank : X → Nat)
    (hr : ∀ x y, le x y → rank x ≤ rank y) (target : Nat → Bool) (alloc : List Nat) :
    ∀ lo, ∃ p : MonotoneBatchPlan X le alloc.length alloc.sum,
      ∀ x, lo ≤ rank x → rank x < lo + capacityOf alloc → p.eval x = target (rank x) := by
  induction alloc with
  | nil =>
    intro lo
    exact ⟨.stop (target lo), fun x hlo hhi =>
      congrArg target (show lo = rank x by change rank x < lo + 1 at hhi; omega)⟩
  | cons k xs ih =>
    intro lo
    let cap := capacityOf xs
    let qs := rankCuts rank hr lo cap k
    let next (w : List Bool) := Classical.choose (ih (lo + cap * yesCount w))
    have hlen : qs.length = k := by simp [qs, rankCuts]
    let p := MonotoneBatchPlan.batch qs next
    have hbudget : qs.length + xs.sum = (k :: xs).sum := by simp [hlen]
    refine ⟨hbudget ▸ p, fun x hlo hhi => ?_⟩
    have hx : (hbudget ▸ p).eval x = p.eval x := MonotoneBatchPlan.eval_cast_budget hbudget p x
    rw [hx]
    let w := qs.map fun q => q.answer x
    change (next w).eval x = target (rank x)
    have hc : cap * (k + 1) = capacityOf (k :: xs) := by simp [capacityOf, cap, Nat.mul_comm]
    have hpos : 0 < cap := capacityOf_pos xs
    have hcount := rankCuts_count rank hr lo cap k x hpos hlo (by simpa only [hc] using hhi)
    have hrw : yesCount w = (rank x - lo) / cap := hcount
    apply Classical.choose_spec (ih (lo + cap * yesCount w)) x
    · rw [hrw, Nat.mul_comm cap]
      have hb := Nat.div_mul_le_self (rank x - lo) cap
      omega
    · rw [hrw, Nat.mul_comm cap]
      change rank x < lo + (rank x - lo) / cap * cap + cap
      have he := Nat.mod_add_div (rank x - lo) cap
      have hl := Nat.mod_lt (rank x - lo) hpos
      rw [Nat.mul_comm cap] at he
      omega

theorem bounded_rank_search {X : Type} {le : X → X → Prop} (rank : X → Nat)
    (hr : ∀ x y, le x y → rank x ≤ rank y) (target : Nat → Bool)
    (a r m : Nat) (bound : ∀ x, rank x ≤ a) (cap : a + 1 ≤ balancedCapacity r m) :
    ∃ p : MonotoneBatchPlan X le r m, ∀ x, p.eval x = target (rank x) := by
  obtain ⟨alloc, hlen, hsum, hcap⟩ := (balanced_capacity_exact r m (a + 1)).mpr cap
  obtain ⟨p, hp⟩ := scheduled_search rank hr target alloc 0
  let p' := p.raiseBudget m hsum
  refine ⟨hlen ▸ p', ?_⟩
  intro x
  have he : (hlen ▸ p').eval x = p'.eval x := by cases hlen; rfl
  rw [he, MonotoneBatchPlan.eval_raiseBudget]
  apply hp x (Nat.zero_le _)
  have hb := bound x
  change a + 1 ≤ capacityOf alloc at hcap
  omega

theorem exact_monotone_budget {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    {a : Nat} (hA : IsRank G g (topSystem n) a) (r m : Nat) :
    (∃ p : MonotoneBatchPlan (CompatibleSystem G) (fun x y => Below x.table y.table) r m,
      ∀ s, p.eval s = g (run s.table)) ↔ a + 1 ≤ balancedCapacity r m := by
  obtain ⟨states, hle, hrank, _, houtput⟩ := ordered_rank_query_maps G g hA
  constructor
  · rintro ⟨p, hp⟩
    have hindex : ∀ i : Fin (a + 1), i.val ≤ p.code (states i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have horder := p.code_ordered (states i.castSucc) (states i.succ)
          (hle _ _ (Nat.le_succ _))
        have hne : p.eval (states i.castSucc) ≠ p.eval (states i.succ) := by
          rw [hp, hp, (houtput _).2, (houtput _).2, hrank, hrank]
          change Bool.xor (g (zeroTranscript n)) (i.val % 2 == 1) ≠
            Bool.xor (g (zeroTranscript n)) ((i.val + 1) % 2 == 1)
          by_cases hz : i.val % 2 = 0
          · have ho : (i.val + 1) % 2 = 1 := by omega
            cases g (zeroTranscript n) <;> simp [hz, ho]
          · have ho : i.val % 2 = 1 := by omega
            have hz' : (i.val + 1) % 2 = 0 := by omega
            cases g (zeroTranscript n) <;> simp [ho, hz']
        have hb := Nat.lt_of_le_of_ne horder.1 (fun he => hne (horder.2 he))
        exact Nat.le_trans (Nat.succ_le_succ ih) hb
    exact Nat.le_trans (Nat.succ_le_succ (hindex (Fin.last a))) (p.code_bounded _)
  · intro h
    let target := fun k => Bool.xor (g (zeroTranscript n)) (k % 2 == 1)
    obtain ⟨p, hp⟩ := bounded_rank_search (canonicalRank g)
      (canonicalRank_monotone g) target a r m (fun s => (houtput s).1) h
    exact ⟨p, fun s => (hp s).trans (houtput s).2.symm⟩

end NPOracle
