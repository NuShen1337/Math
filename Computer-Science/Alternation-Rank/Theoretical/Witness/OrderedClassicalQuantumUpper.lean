import Theoretical.Witness.ClassicalBitSchedule
import Paper.MonotoneBatches
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace NPOracle.QuantumQuery

open OrderedGramSDP OrderedAdversary

private def intervalCapacity (width : Nat → Nat) (r t : Nat) : Nat :=
  ∏ u ∈ Finset.Ico t r, (width u + 1)

private theorem interval_capacity_pos (width : Nat → Nat) (r t : Nat) :
    0 < intervalCapacity width r t :=
  Finset.prod_pos fun u _ => Nat.succ_pos (width u)

private theorem interval_capacity_step (width : Nat → Nat) {r t : Nat} (ht : t < r) :
    intervalCapacity width r t = (width t + 1) * intervalCapacity width r (t + 1) :=
  Finset.prod_eq_prod_Ico_succ_bot ht _

private def lowerRank (width : Nat → Nat) {r : Nat} (t : Nat)
    (h : ResponseHistory width r) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin r => u.val < t),
    intervalCapacity width r (u.val + 1) * yesCount (List.ofFn (h u))

private theorem lower_rank_agrees {width : Nat → Nat} {r t : Nat}
    {x y : ResponseHistory width r} (h : ∀ u, u.val < t → x u = y u) :
    lowerRank width t x = lowerRank width t y := by
  unfold lowerRank
  exact Finset.sum_congr rfl (fun u hu => by rw [h u (Finset.mem_filter.mp hu).2])

private theorem lower_rank_step {width : Nat → Nat} {r : Nat} (t : Fin r)
    (x y : ResponseHistory width r) (h : ∀ u, u.val < t.val → x u = y u) :
    lowerRank width (t.val + 1) y =
      lowerRank width t.val x + intervalCapacity width r (t.val + 1) *
        yesCount (List.ofFn (y t)) := by
  have hfilter : Finset.univ.filter (fun u : Fin r => u.val < t.val + 1) =
      insert t (Finset.univ.filter (fun u : Fin r => u.val < t.val)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  rw [lowerRank, hfilter, Finset.sum_insert (by simp)]
  rw [Nat.add_comm]
  exact congrArg (· + _) (lower_rank_agrees h).symm

private def extendHistory {width : Nat → Nat} {r : Nat} {t : Fin r}
    (h : PastResponses width t) : ResponseHistory width r :=
  fun u => if hu : u < t then h ⟨u, hu⟩ else fun _ => false

private def intervalSearch (a : Nat) (width : Nat → Nat) (r : Nat) :
    ClassicalBitSchedule (Fin (a + 2)) width r where
  ask t h j :=
    ⟨min (a + 1) (lowerRank width t.val (extendHistory h) +
      intervalCapacity width r (t.val + 1) * (j.val + 1)),
      Nat.lt_succ_of_le (min_le_left ..)⟩
  output h := lowerRank width r h % 2 == 1

private theorem interval_search_query {a r : Nat} {width : Nat → Nat} (t : Fin r)
    (history : ResponseHistory width r) (i : Fin (a + 1)) (j : Fin (width t.val)) :
    thresholdAnswer i ((intervalSearch a width r).ask t (fun u => history u.val) j) =
      decide (lowerRank width t.val history +
        intervalCapacity width r (t.val + 1) * (j.val + 1) ≤ i.val) := by
  have he : lowerRank width t.val (extendHistory (t := t) fun u => history u.val) =
      lowerRank width t.val history := by
    apply lower_rank_agrees
    intro u hu
    rw [extendHistory, dite_eq_left (show u < t from hu)]
  simp [intervalSearch, he, thresholdAnswer, min_le_iff, Nat.not_le_of_lt i.isLt]

private theorem history_unqueried {Q : Type} {width : Nat → Nat} {r : Nat}
    (P : ClassicalBitSchedule Q width r) (answer : Q → Bool) (s : Nat) (u : Fin r)
    (hu : s ≤ u.val) : P.history answer s u = fun _ => false := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs : s < r := lt_trans (by omega : s < u.val) u.isLt
    have hne : u ≠ (⟨s, hs⟩ : Fin r) := by
      intro e
      have he := congrArg Fin.val e
      change u.val = s at he
      omega
    simpa only [ClassicalBitSchedule.history, dite_eq_left hs, ClassicalBitSchedule.update,
      Function.update_of_ne hne] using ih (by omega)

private theorem yes_count_initial (k j : Nat) :
    yesCount (List.ofFn fun i : Fin k => decide (i.val + 1 ≤ j)) = min k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    cases j with
    | zero =>
      simp [yesCount, List.ofFn_succ, List.ofFn_const, List.count_replicate]
    | succ j =>
      unfold yesCount at ih ⊢
      simpa [List.ofFn_succ, Nat.succ_min_succ] using ih j

private theorem interval_count {k lower cap x : Nat} (hp : 0 < cap) (hlo : lower ≤ x)
    (hhi : x < lower + (k + 1) * cap) :
    yesCount (List.ofFn fun i : Fin k => decide (lower + cap * (i.val + 1) ≤ x)) =
      (x - lower) / cap := by
  let j := (x - lower) / cap
  have hj : j ≤ k := by
    apply Nat.le_of_lt_succ
    have hsub : x - lower < (k + 1) * cap := by omega
    exact (Nat.div_lt_iff_lt_mul hp).mpr hsub
  have he : (fun i : Fin k => decide (lower + cap * (i.val + 1) ≤ x)) =
      (fun i : Fin k => decide (i.val + 1 ≤ j)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    dsimp [j]
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm (i.val + 1)]
    omega
  rw [he, yes_count_initial, min_eq_right hj]

private theorem interval_search_bounds {a r : Nat} {width : Nat → Nat}
    (hc : a + 1 ≤ intervalCapacity width r 0) (i : Fin (a + 1)) (s : Nat) (hs : s ≤ r) :
    let h := (intervalSearch a width r).history (thresholdAnswer i) s
    lowerRank width s h ≤ i.val ∧ i.val < lowerRank width s h + intervalCapacity width r s := by
  induction s with
  | zero =>
    change lowerRank width 0 _ ≤ i.val ∧ i.val < lowerRank width 0 _ + _
    simp [lowerRank, i.isLt.trans_le hc]
  | succ s ih =>
    have hsr : s < r := hs
    let t : Fin r := ⟨s, hsr⟩
    let P := intervalSearch a width r
    let h := P.history (thresholdAnswer i) s
    let lower := lowerRank width s h
    let cap := intervalCapacity width r (s + 1)
    let next := P.update (thresholdAnswer i) h t
    change lowerRank width (s + 1) (P.history (thresholdAnswer i) (s + 1)) ≤ i.val ∧
      i.val < lowerRank width (s + 1) (P.history (thresholdAnswer i) (s + 1)) + cap
    rw [ClassicalBitSchedule.history, dite_eq_left hsr]
    change lowerRank width (s + 1) next ≤ i.val ∧ i.val < lowerRank width (s + 1) next + cap
    have hkeep (u : Fin r) (hu : u.val < t.val) : h u = next u := by
      have hne : u ≠ t := ne_of_lt hu
      simp [next, ClassicalBitSchedule.update, Function.update_of_ne hne]
    have hrecord : next t = fun j : Fin (width s) => decide (lower + cap * (j.val + 1) ≤ i.val) := by
      have hz := history_unqueried P (thresholdAnswer i) s t le_rfl
      funext j
      simp only [next, ClassicalBitSchedule.update, Function.update_self, show h t = _ from hz, Bool.false_xor]
      exact interval_search_query t h i j
    obtain ⟨hlo, hhi⟩ := ih hsr.le
    change lower ≤ i.val at hlo
    change i.val < lower + intervalCapacity width r s at hhi
    rw [interval_capacity_step width hsr] at hhi
    have hp : 0 < cap := interval_capacity_pos width r (s + 1)
    rw [lower_rank_step t h next hkeep, hrecord, interval_count hp hlo hhi]
    change lower + cap * ((i.val - lower) / cap) ≤ i.val ∧
      i.val < lower + cap * ((i.val - lower) / cap) + cap
    have hmod := Nat.mod_add_div (i.val - lower) cap
    have hrem := Nat.mod_lt (i.val - lower) hp
    omega

private theorem interval_search_exact {a r : Nat} {width : Nat → Nat}
    (hc : a + 1 ≤ intervalCapacity width r 0) (i : Fin (a + 1)) :
    (intervalSearch a width r).eval (thresholdAnswer i) = parityLabel i := by
  obtain ⟨hlo, hhi⟩ := interval_search_bounds hc i r le_rfl
  simp [intervalCapacity] at hhi
  have he : lowerRank width r ((intervalSearch a width r).history (thresholdAnswer i) r) = i.val := by
    omega
  simp [ClassicalBitSchedule.eval, intervalSearch, parityLabel] at he ⊢
  rw [he]

/-- Classical interval search remains exact in the coherent bit-query model
with the same fixed widths and the same number of batches. -/
theorem ordered_classical_schedule_upper {a r : Nat} {width : Nat → Nat}
    (hc : a + 1 ≤ ∏ t : Fin r, (width t.val + 1)) :
    LinearBitAchieves a width r 1 := by
  have hc' : a + 1 ≤ intervalCapacity width r 0 := by
    rwa [intervalCapacity, ← Finset.range_eq_Ico,
      ← Fin.prod_univ_eq_prod_range (fun t => width t + 1)]
  obtain ⟨B, finite, P, hgate, hp⟩ := (intervalSearch a width r).realize (Fin.last (a + 1)) thresholdAnswer
  let _ : Fintype B := finite
  exact ⟨B, finite, P, ⟨fun _ => LinearIsometry.id, fun t _ x => (hgate t x).symm⟩,
    fun i => le_of_eq ((interval_search_exact hc' i) ▸ (hp i).symm)⟩

/-- The balanced classical budget is attainable using coherent bit queries. -/
theorem ordered_classical_balanced_upper {a r m : Nat} (hb : a + 1 ≤ balancedCapacity r m) :
    ∃ width : Nat → Nat, (∑ t : Fin r, width t.val) ≤ m ∧ LinearBitAchieves a width r 1 := by
  obtain ⟨alloc, hlen, hsum, hp⟩ := (balanced_capacity_exact r m (a + 1)).mpr hb
  subst r
  let width (t : Nat) := (alloc[t]?).getD 0
  have hwidth (t : Fin alloc.length) : width t.val = alloc[t.val] := by
    simp [width]
  refine ⟨width, ?_, ordered_classical_schedule_upper ?_⟩
  · rw [← List.sum_ofFn, show (List.ofFn fun t : Fin alloc.length => width t.val) = alloc by
      simp only [hwidth, List.ofFn_getElem]]
    exact hsum
  · rw [← List.prod_ofFn, show (List.ofFn fun t : Fin alloc.length => width t.val + 1) =
      alloc.map (· + 1) by simpa only [hwidth] using List.ofFn_getElem_eq_map alloc (· + 1)]
    exact hp

/-- A uniform width gives r(b-1) total queries whenever a+1 is at most b to the r. -/
theorem ordered_classical_uniform_upper {a r b : Nat} (hb : 0 < b) (hc : a + 1 ≤ b ^ r) :
    LinearBitAchieves a (fun _ => b - 1) r 1 :=
  ordered_classical_schedule_upper (by simpa [Nat.sub_add_cancel hb] using hc)

/-- The classical uniform allocation with r batches has the manuscript's
ceiling-root width, and computes ordered parity with certainty. -/
theorem ordered_classical_root_upper {a r : Nat} (hr : 0 < r) :
    LinearBitAchieves a (fun _ => ⌈(a + 1 : ℝ) ^ (1 / (r : ℝ))⌉₊ - 1) r 1 := by
  let N : ℝ := a + 1
  let x : ℝ := N ^ (1 / (r : ℝ))
  have hN : 0 < N := by positivity
  have hx : 0 < x := Real.rpow_pos_of_pos hN _
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpow : x ^ r = N := by
    rw [← Real.rpow_mul_natCast hN.le]
    rw [div_mul_cancel₀ _ hr', Real.rpow_one]
  have hc : x ^ r ≤ (⌈x⌉₊ : ℝ) ^ r :=
    pow_le_pow_left₀ hx.le (Nat.le_ceil x) r
  rw [hpow] at hc
  apply ordered_classical_uniform_upper (Nat.ceil_pos.mpr hx)
  change (a + 1 : ℝ) ≤ (⌈x⌉₊ : ℝ) ^ r at hc
  exact_mod_cast hc

end NPOracle.QuantumQuery
