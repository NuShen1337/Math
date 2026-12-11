import Theoretical.Witness.WitnessBatchesModel
import Theoretical.Witness.ClassicalWitnessLift
import Paper.RandomizedReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NPOracle

namespace WitnessBatchPlan

variable {labels marks a r m : Nat}

private theorem askBatch_eval (qs : List (WitnessQuestion labels marks))
    (next : List Bool → OracleDecision (WitnessQuestion labels marks) Bool)
    (answer : WitnessQuestion labels marks → Bool) :
    (askBatch qs next).eval answer = (next (qs.map answer)).eval answer := by
  induction qs generalizing next with
  | nil => rfl
  | cons q qs ih => exact ih _

private noncomputable def translate
    (z : Witnesses labels marks) (active : Fin (a + 1) → Fin labels → Prop) :
    {r m : Nat} → WitnessBatchPlan labels marks r m → MonotoneBatchPlan (Fin (a + 1)) (· ≤ ·) r m
  | _, _, .stop b => .stop b
  | _, _, .direct u next => translate z active (next ((WitnessQuestion.member u).monotoneAnswer (· ≤ ·) active 0 z))
  | _, _, .batch (m := m) qs next =>
    let mk (q : WitnessQuestion labels marks) : MonotoneTest (Fin (a + 1)) (· ≤ ·) :=
      ⟨fun i => q.monotoneAnswer (· ≤ ·) active i z, fun _ _ h =>
        q.monotone_answer_of_le (le := (· ≤ ·)) (fun h₁ h₂ => le_trans h₁ h₂) active h z⟩
    (congrArg (· + m) (qs.length_map mk).symm) ▸ .batch (qs.map mk) (fun bits => translate z active (next bits))

private theorem translated_eval (p : WitnessBatchPlan labels marks r m)
    (z : Witnesses labels marks) (active : Fin (a + 1) → Fin labels → Prop)
    (i : Fin (a + 1)) :
    (translate z active p).eval i =
      p.tree.eval (fun q => q.monotoneAnswer (· ≤ ·) active i z) := by
  induction p with
  | stop b => rfl
  | direct u next ih =>
    unfold translate tree OracleDecision.eval
    exact ih _
  | batch qs next ih =>
    simp only [translate, MonotoneBatchPlan.eval_cast_budget, MonotoneBatchPlan.eval,
      List.map_map, Function.comp_def, tree, askBatch_eval]
    exact ih _

private theorem answer_final (z : Witnesses labels marks)
    (active : Fin (a + 1) → Fin labels → Prop) (htop : ∀ e, active (Fin.last a) e)
    (q : WitnessQuestion labels marks) :
    q.answer (active (Fin.last a)) z = q.monotoneAnswer (· ≤ ·) active (Fin.last a) z := by
  classical
  cases q with
  | member u =>
    apply decide_eq_decide.mpr
    exact and_iff_right (htop u.1)
  | nondet branches cost bounded =>
    apply decide_eq_decide.mpr
    constructor
    · intro h j hj
      have he : j = Fin.last a := le_antisymm (Fin.le_last j) hj
      exact he.symm ▸ h
    · exact fun h => h _ le_rfl

private theorem mixture_with_bad {Ω : Type} [Fintype Ω] (prior : Ω → ℝ)
    (hp : ∀ x, 0 ≤ prior x) (hn : ∑ x, prior x = 1)
    (actual simulate : Ω → Fin (a + 1) → Bool)
    (bad : Ω → Prop) (hs : ∀ x, ¬ bad x → actual x = simulate x)
    (k : Nat) (hk : k ≤ a)
    (hchange : ∀ x, wordChanges (simulate x) ≤ k)
    (δ p : ℝ) (hδ : (∑ x, prior x * ((indicator (bad x) 1 : Nat) : ℝ)) ≤ δ)
    (hsucc : ∀ i, p ≤ ∑ x, prior x * ((indicator (actual x i = parityLabel i) 1 : Nat) : ℝ)) :
    p ≤ (1 - δ) * minimax a k + δ := by
  classical
  let b := ∑ x, prior x * ((indicator (bad x) 1 : Nat) : ℝ)
  let goodWeight (x : Ω) := if bad x then 0 else prior x
  have hmass : (∑ x, goodWeight x) = 1 - b := by
    rw [← hn, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : bad x <;> simp [goodWeight, hx, indicator]
  have hvm : minimax a k ≤ 1 := by
    unfold minimax
    split
    · exact le_rfl
    · split
      · apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by assumption)))).mpr
        exact_mod_cast Nat.sub_le _ _
      · apply (div_le_one (by positivity)).mpr
        exact_mod_cast Nat.sub_le _ _
  have hm₀ : 0 ≤ 1 - b := by
    rw [← hmass]
    apply Finset.sum_nonneg
    intro x _
    by_cases hx : bad x <;> simp [goodWeight, hx, hp]
  have hrow (i : Fin (a + 1)) :
      p - b ≤ ∑ x, goodWeight x * ((indicator (simulate x i = parityLabel i) 1 : Nat) : ℝ) := by
    apply (sub_le_sub_right (hsucc i) b).trans
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [goodWeight]
    by_cases hx : bad x
    · rw [ite_eq_left hx, zero_mul, indicator_true hx, Nat.cast_one, mul_one]
      have hb' : (indicator (actual x i = parityLabel i) 1 : Nat) ≤ 1 := by
        unfold indicator
        split <;> omega
      have hb'' : ((indicator (actual x i = parityLabel i) 1 : Nat) : ℝ) ≤ 1 := by exact_mod_cast hb'
      linarith only [mul_le_mul_of_nonneg_left hb'' (hp x)]
    · rw [ite_eq_right hx, indicator_false hx, Nat.cast_zero, mul_zero, sub_zero, hs x hx]
  have htarget : p ≤ (1 - b) * minimax a k + b := by
    by_cases hzero : 1 - b = 0
    · have hgzero (x : Ω) : goodWeight x = 0 := by
        have hp' (x : Ω) : 0 ≤ goodWeight x := by by_cases hx : bad x <;> simp [goodWeight, hx, hp]
        have hl := Finset.single_le_sum (fun x _ => hp' x) (Finset.mem_univ x)
        rw [hmass, hzero] at hl
        exact le_antisymm hl (hp' x)
      have hr := hrow 0
      simp only [hgzero, zero_mul, Finset.sum_const_zero] at hr
      rw [hzero, zero_mul, zero_add]
      linarith only [hr]
    · let normalized (x : Ω) := goodWeight x / (1 - b)
      have hpos := lt_of_le_of_ne hm₀ (Ne.symm hzero)
      have hnorm : ∑ x, normalized x = 1 := by
        simp only [normalized, div_eq_mul_inv, ← Finset.sum_mul, hmass, mul_inv_cancel₀ hzero]
      have hnonneg (x : Ω) : 0 ≤ normalized x := by
        apply div_nonneg _ hm₀
        by_cases hx : bad x <;> simp [goodWeight, hx, hp]
      have hv := weighted_word_upper normalized hnonneg hnorm simulate hchange ((p - b) / (1 - b))
        (fun i => by
          calc
            _ ≤ (∑ x, goodWeight x * ((indicator (simulate x i = parityLabel i) 1 : Nat) : ℝ)) / (1 - b) :=
              div_le_div_of_nonneg_right (hrow i) hm₀
            _ = _ := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro x _
              change _ = normalized x * ((indicator (simulate x i = parityLabel i) 1 : Nat) : ℝ)
              simp only [normalized, div_eq_mul_inv]
              ring) hk
      have hh : p - b ≤ minimax a k * (1 - b) := (div_le_iff₀ hpos).mp hv
      linarith only [hh]
  apply htarget.trans
  have hinc : b ≤ δ := hδ
  nlinarith only [mul_nonneg (sub_nonneg.mpr hinc) (sub_nonneg.mpr hvm)]

/-- Q3b for any nested family of hidden-witness activation sets, including
arbitrary direct base queries. The final oracle activates every label. -/
theorem hidden_batch_minimax {Tape : Type} [Fintype Tape]
    (prior : Tape → ℝ) (hp : ∀ t, 0 ≤ prior t) (hn : ∑ t, prior t = 1)
    (hmarks : 0 < marks) (active : Fin (a + 1) → Fin labels → Prop)
    (hm : ∀ {i j}, i ≤ j → ∀ e, active i e → active j e)
    (htop : ∀ e, active (Fin.last a) e)
    (plans : Tape → WitnessBatchPlan labels marks r m) (budget : Nat)
    (hbudget : ∀ i t z, (((plans t).tree.trace (fun q => q.answer (active i) z)).map
      WitnessQuestion.cost).sum ≤ budget)
    (p : ℝ)
    (hsucc : ∀ i, p ≤ ∑ t, prior t * ∑ z, uniformPrior _ z * correctness active (plans t) z i) :
    let δ := min 1 ((a : ℝ) * budget / marks)
    let K := min a (balancedCapacity r m - 1)
    p ≤ (1 - δ) * minimax a K + δ := by
  classical
  let Ω := Witnesses labels marks
  let W (x : Tape × Ω) := prior x.1 * uniformPrior Ω x.2
  let actual (x : Tape × Ω) (i : Fin (a + 1)) :=
    (plans x.1).tree.eval (fun q => q.answer (active i) x.2)
  let sim (x : Tape × Ω) (i : Fin (a + 1)) :=
    (plans x.1).tree.eval (fun q => q.monotoneAnswer (· ≤ ·) active i x.2)
  let bad (x : Tape × Ω) := ∃ j : Fin a, actual x j.castSucc ≠ sim x j.castSucc
  let _ : Nonempty Ω := ⟨fun _ => ⟨0, hmarks⟩⟩
  have hW (x : Tape × Ω) : 0 ≤ W x := mul_nonneg (hp _) (uniformPrior_nonneg _)
  have hsum : ∑ x, W x = 1 := by
    simp only [W, Fintype.sum_prod_type, ← Finset.mul_sum, uniformPrior_total Ω, mul_one, hn]
  have hgood (x : Tape × Ω) (hx : ¬ bad x) : actual x = sim x := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      unfold actual sim
      congr 1
      funext q
      exact answer_final x.2 active htop q
    | cast j => exact Classical.byContradiction (fun he => hx ⟨j, he⟩)
  let K := min a (balancedCapacity r m - 1)
  have hchange (x : Tape × Ω) : wordChanges (sim x) ≤ K := by
    have he : sim x = fun i => (translate x.2 active (plans x.1)).eval i := by
      funext i
      exact (translated_eval (plans x.1) x.2 active i).symm
    rw [he]
    simpa only [Bool.false_xor, id_eq, K] using
      batch_prediction_changes (translate x.2 active (plans x.1)) id (fun _ _ h => h) false
  have hround (j : Fin a) :
      (∑ x : Tape × Ω, W x * ((indicator (actual x j.castSucc ≠ sim x j.castSucc) 1 : Nat) : ℝ)) ≤
        (budget : ℝ) / marks := by
    simp only [W, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    calc
      _ ≤ ∑ t, prior t * ((budget : ℝ) / marks) := by
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left _ (hp t)
        have hh := hidden_witness_mean_mismatch (le := (· ≤ ·)) (active := active)
          (fun _ => le_rfl) hm j.castSucc hmarks (plans t).tree budget (hbudget j.castSucc t)
        apply le_trans _ hh
        apply Finset.sum_le_sum
        intro z _
        let different := actual (t, z) j.castSucc ≠ sim (t, z) j.castSucc
        change uniformPrior Ω z * ((indicator different 1 : Nat) : ℝ) ≤
          uniformPrior Ω z * (@ite ℝ different (Classical.propDecidable _) 1 0)
        by_cases he : different <;> simp [he, indicator]
      _ = _ := by rw [← Finset.sum_mul, hn, one_mul]
  have hbad : (∑ x, W x * ((indicator (bad x) 1 : Nat) : ℝ)) ≤
      min 1 ((a : ℝ) * budget / marks) := by
    apply le_min
    · calc
        _ ≤ ∑ x, W x := by
          apply Finset.sum_le_sum
          intro x _
          have he : ((indicator (bad x) 1 : Nat) : ℝ) ≤ 1 := by
            by_cases hx : bad x <;> simp [indicator, hx]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hW x)
        _ = 1 := hsum
    · calc
        _ ≤ ∑ x : Tape × Ω, ∑ j : Fin a,
            W x * ((indicator (actual x j.castSucc ≠ sim x j.castSucc) 1 : Nat) : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (hW x)
          by_cases hx : bad x
          · obtain ⟨j, hj⟩ := hx
            have hh := Finset.single_le_sum (s := Finset.univ) (a := j)
              (f := fun j => ((indicator (actual x j.castSucc ≠ sim x j.castSucc) 1 : Nat) : ℝ))
              (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
            simpa only [indicator_true (show bad x from ⟨j, hj⟩), indicator_true hj] using hh
          · exact (by rw [indicator_false hx, Nat.cast_zero]; exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
        _ = ∑ j : Fin a, ∑ x : Tape × Ω,
            W x * ((indicator (actual x j.castSucc ≠ sim x j.castSucc) 1 : Nat) : ℝ) := Finset.sum_comm
        _ ≤ ∑ _j : Fin a, (budget : ℝ) / marks := Finset.sum_le_sum (fun j _ => hround j)
        _ = _ := by simp [mul_div_assoc]
  apply mixture_with_bad W hW hsum actual sim bad hgood K (Nat.min_le_left _ _) hchange _ p hbad
  intro i
  simpa only [W, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, actual, correctness] using hsucc i

/-- Position-count form of the optimal randomized word bound, used to
obtain the round-capacity inequality in Q3a. -/
theorem minimax_le_position (a k : Nat) (hk : k ≤ a) :
    minimax a k ≤ 1 / 2 + ((k + 1 : Nat) : ℝ) / (2 * (a + 1)) := by
  unfold minimax
  by_cases ha : a = 0
  · have hk₀ : k = 0 := by omega
    subst a
    subst k
    norm_num
  · rw [ite_eq_right ha]
    have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    have hN : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    by_cases he : (a - k) % 2 = 0
    · rw [ite_eq_left he, Nat.cast_succ]
      have hnum : 2 * (a - (a - k) / 2) = a + k := by omega
      have hnum' : (2 : ℝ) * ((a - (a - k) / 2 : Nat) : ℝ) = a + k := by exact_mod_cast hnum
      have hfrac : ((a - (a - k) / 2 : Nat) : ℝ) / a =
          1 / 2 + (k : ℝ) / (2 * a) := by
        field_simp
        linarith only [hnum']
      rw [hfrac]
      apply add_le_add (le_refl _)
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [show (k : ℝ) ≤ a by exact_mod_cast hk]
    · rw [ite_eq_right he, Nat.cast_succ]
      have hnum : 2 * (a + 1 - (a - k + 1) / 2) = a + k + 1 := by omega
      have hnum' : (2 : ℝ) * ((a + 1 - (a - k + 1) / 2 : Nat) : ℝ) = a + k + 1 := by
        exact_mod_cast hnum
      apply (div_le_iff₀ hN).mpr
      field_simp
      linarith only [hnum']

theorem hidden_batch_capacity {Tape : Type} [Fintype Tape]
    (prior : Tape → ℝ) (hp : ∀ t, 0 ≤ prior t) (hn : ∑ t, prior t = 1)
    (hmarks : 0 < marks) (active : Fin (a + 1) → Fin labels → Prop)
    (hm : ∀ {i j}, i ≤ j → ∀ e, active i e → active j e)
    (htop : ∀ e, active (Fin.last a) e)
    (plans : Tape → WitnessBatchPlan labels marks r m) (budget : Nat)
    (hbudget : ∀ i t z, (((plans t).tree.trace (fun q => q.answer (active i) z)).map
      WitnessQuestion.cost).sum ≤ budget)
    (p : ℝ)
    (hsucc : ∀ i, p ≤ ∑ t, prior t * ∑ z, uniformPrior _ z * correctness active (plans t) z i) :
    let δ := min 1 ((a : ℝ) * budget / marks)
    (2 * p - 1 - 2 * δ) * (a + 1) ≤ balancedCapacity r m := by
  let δ := min 1 ((a : ℝ) * budget / marks)
  let K := min a (balancedCapacity r m - 1)
  have h := hidden_batch_minimax prior hp hn hmarks active hm htop plans budget hbudget p hsucc
  change p ≤ (1 - δ) * minimax a K + δ at h
  have hδ : 0 ≤ δ := le_min (by norm_num) (by positivity)
  have hnonneg : 0 ≤ minimax a K := by
    unfold minimax
    split <;> positivity
  have hp₀ : p ≤ minimax a K + δ := by nlinarith only [h, mul_nonneg hδ hnonneg]
  have hbound := minimax_le_position a K (Nat.min_le_left _ _)
  have hcap : K + 1 ≤ balancedCapacity r m := by
    have hk : K ≤ balancedCapacity r m - 1 := Nat.min_le_right _ _
    have hpos := balancedCapacity_pos r m
    omega
  have hN : (0 : ℝ) < 2 * ((a : ℝ) + 1) := by positivity
  have hp₁ : p - δ - 1 / 2 ≤ ((K + 1 : Nat) : ℝ) / (2 * (a + 1)) := by
    linarith only [hp₀, hbound]
  have hmul := (le_div_iff₀ hN).mp hp₁
  change (2 * p - 1 - 2 * δ) * (a + 1) ≤ _
  have hcap' : ((K + 1 : Nat) : ℝ) ≤ balancedCapacity r m := Nat.cast_le.mpr hcap
  nlinarith only [hmul, hcap']

end WitnessBatchPlan

end NPOracle
