import Theoretical.Quantum.OrderedAdversaryModel
import Theoretical.Quantum.OrderedCutTree
import Theoretical.Quantum.OrderedPhase
import Theoretical.Quantum.MeasurementOverlap
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NPOracle

namespace OrderedAdversary

variable {B : Type} [Fintype B] {a : Nat} {width : Nat → Nat}

private theorem kernel_symm (i j : Nat) : kernel i j = kernel j i := by
  rw [kernel, kernel, max_comm i j, min_comm i j]
  by_cases h : i % 2 = j % 2 <;> simp [h, eq_comm]

theorem kernel_nonneg (i j : Nat) : 0 ≤ kernel i j := by
  unfold kernel
  split <;> positivity

private theorem kernel_le (i j : Nat) (h : i < j) : kernel i j ≤ 1 / ((j - i : Nat) : ℝ) := by
  unfold kernel
  rw [max_eq_right h.le, min_eq_left h.le]
  split
  · positivity
  · exact le_rfl

private theorem kernel_step (i n : Nat) (hi : i < n) : kernel i n = oddReciprocal (n - i) := by
  rw [kernel, oddReciprocal, max_eq_right hi.le, min_eq_left hi.le]
  by_cases he : i % 2 = n % 2
  · simp [he, show ¬ (n - i) % 2 = 1 by omega]
  · simp [he, show (n - i) % 2 = 1 by omega]

private theorem column_sum (n : Nat) :
    (∑ i ∈ Finset.range n, kernel i n) = ∑ j ∈ Finset.range n, oddReciprocal (j + 1) := by
  rw [← Finset.sum_range_reflect (fun i => kernel i n)]
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  have hlt : n - 1 - i < n := by omega
  rw [kernel_step _ n hlt, show n - (n - 1 - i) = i + 1 by omega]

private theorem kernel_total (n : Nat) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, kernel i j) =
      2 * ∑ j ∈ Finset.range n, ((n : ℝ) - j - 1) * oddReciprocal (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ (f := fun j => kernel _ j), Finset.sum_add_distrib]
    rw [show kernel n n = 0 by simp [kernel], add_zero, ih]
    have hsym : (∑ j ∈ Finset.range n, kernel n j) = ∑ j ∈ Finset.range n, kernel j n :=
      Finset.sum_congr rfl fun j _ => kernel_symm n j
    rw [hsym, column_sum, Finset.sum_range_succ (f := fun j => ((n + 1 : Nat) - (j : ℝ) - 1) *
      oddReciprocal (j + 1))]
    simp only [Nat.cast_succ]
    have hcol (j : Nat) : ((n : ℝ) + 1 - j - 1) * oddReciprocal (j + 1) =
        ((n : ℝ) - j - 1) * oddReciprocal (j + 1) + oddReciprocal (j + 1) := by ring
    simp only [hcol, Finset.sum_add_distrib]
    ring

theorem initial_weight_odd_sum (a : Nat) :
    initialWeight a = (2 / (a + 1 : ℝ)) *
      ∑ j ∈ Finset.range (a + 1), ((a : ℝ) - j) * oddReciprocal (j + 1) := by
  unfold initialWeight
  have hi (i : Fin (a + 1)) := Fin.sum_univ_eq_sum_range (fun j => kernel i.val j) (a + 1)
  simp_rw [hi]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (a + 1), kernel i j) (a + 1)]
  rw [kernel_total]
  simp only [Nat.cast_succ]
  have hsum : (∑ j ∈ Finset.range (a + 1), ((a : ℝ) + 1 - j - 1) * oddReciprocal (j + 1)) =
      ∑ j ∈ Finset.range (a + 1), ((a : ℝ) - j) * oddReciprocal (j + 1) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

private theorem batchWord_agrees_away (qs : List (ThresholdPhase a)) (i j : Fin (a + 1))
    (h : ¬ ∃ cut ∈ qs, min i.val j.val < cut.1.val ∧ cut.1.val ≤ max i.val j.val) :
    batchPhaseWord qs i = batchPhaseWord qs j := by
  induction qs with
  | nil => rfl
  | cons cut qs ih =>
    have htail := ih (fun ⟨u, hu, he⟩ => h ⟨u, List.mem_cons_of_mem _ hu, he⟩)
    have hcut : thresholdPhase cut i = thresholdPhase cut j := by
      have hc : cut.1.val ≤ i.val ↔ cut.1.val ≤ j.val := by
        constructor
        · intro hi
          by_contra! hj
          exact h ⟨cut, List.mem_cons_self, (min_le_right _ _).trans_lt hj, hi.trans (le_max_left _ _)⟩
        · intro hj
          by_contra! hi
          exact h ⟨cut, List.mem_cons_self, (min_le_left _ _).trans_lt hi, hj.trans (le_max_right _ _)⟩
      rw [thresholdPhase, thresholdPhase, decide_eq_decide.mpr hc]
    simp only [batchPhaseWord, List.foldr_cons]
    change Bool.xor (thresholdPhase cut i) (batchPhaseWord qs i) =
      Bool.xor (thresholdPhase cut j) (batchPhaseWord qs j)
    rw [hcut, htail]

theorem cut_word_quadratic {W : Type} [DecidableEq W] (qs : List Nat) (word : Fin (a + 1) → W)
    (x : Fin (a + 1) → ℝ) (k : Nat) (hwidth : qs.length ≤ k)
    (hinterior : ∀ i j : Fin (a + 1),
      (¬ ∃ cut ∈ qs, min i.val j.val < cut ∧ cut ≤ max i.val j.val) → word i = word j) :
    (∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
      (if word i ≠ word j then kernel i.val j.val else 0) * x i * x j) ≤
      (Real.pi + 1) * Nat.clog 2 (k + 1) * ∑ i : Fin (a + 1), x i ^ 2 := by
  classical
  let S := qs.toFinset
  let w (i : Nat) := if hi : i < a + 1 then some (word ⟨i, hi⟩) else none
  let y (i : Nat) := if hi : i < a + 1 then x ⟨i, hi⟩ else 0
  let K (i j : Nat) := if i < a + 1 ∧ j < a + 1 ∧ w i ≠ w j then kernel i j else 0
  have hs (i j : Nat) : K i j = K j i := by
    simp only [K, kernel_symm i j, and_left_comm, ne_comm]
  have hk (i j : Nat) (hij : i < j) : 0 ≤ K i j ∧ K i j ≤ 1 / ((j - i : Nat) : ℝ) := by
    unfold K
    split
    · exact ⟨kernel_nonneg i j, kernel_le i j hij⟩
    · exact ⟨le_rfl, by positivity⟩
  have hz (i j : Nat) (hn : ¬ ∃ p ∈ S, min i j < p ∧ p ≤ max i j) : K i j = 0 := by
    unfold K
    split
    · rename_i h
      have he : w i = w j := by
        simp only [w, dite_eq_left h.1, dite_eq_left h.2.1]
        apply congrArg some
        apply hinterior
        rintro ⟨cut, hc, hl, hr⟩
        exact hn ⟨cut, List.mem_toFinset.mpr hc, hl, hr⟩
      exact (h.2.2 he).elim
    · rfl
  have h := HilbertBound.logarithmic_cut_quadratic S K y (a + 1) hs hk hz
  simp only [← Fin.sum_univ_eq_sum_range] at h
  have hcard : S.card ≤ k := (List.toFinset_card_le _).trans hwidth
  have hmass : 0 ≤ ∑ i : Fin (a + 1), x i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.clog_mono_right 2 (Nat.add_le_add_right hcard 1)))
      (by positivity)) hmass)
  simpa only [K, y, w, Fin.isLt, dite_eq_left, true_and, ne_eq, Option.some.injEq] using h

private theorem norm_phase_state (s : B → Bool) (x : EuclideanSpace ℂ B) : ‖phaseState s x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  change ‖if s b then -x b else x b‖ ^ 2 = _
  cases s b <;> simp

private theorem state_unit (P : PhasePlan B a width) (t : Nat) (i : Fin (a + 1)) :
    ‖P.state t i‖ = 1 := by
  induction t with
  | zero => exact P.unit_initial
  | succ t ih => simpa only [PhasePlan.state, runPrefix, LinearIsometry.norm_map, norm_phase_state] using ih

private theorem phase_inner_sub (s t : B → Bool) (x y : EuclideanSpace ℂ B) :
    (inner ℂ x y).re - (inner ℂ (phaseState s x) (phaseState t y)).re ≤
      2 * ∑ b, if s b ≠ t b then ‖x b‖ * ‖y b‖ else 0 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have hr := Complex.re_le_norm (y b * (starRingEnd ℂ) (x b))
  rw [norm_mul, Complex.norm_conj, mul_comm ‖y b‖] at hr
  simp only [RCLike.inner_apply]
  change (y b * (starRingEnd ℂ) (x b)).re -
    ((if t b then -y b else y b) * (starRingEnd ℂ) (if s b then -x b else x b)).re ≤ _
  cases s b <;> cases t b <;> simp [map_neg, mul_neg, neg_mul]
  all_goals
    simp at hr
    linarith only [hr]

theorem progress_initial (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1) :
    progressOf (a := a) (fun _ => x) = initialWeight a := by
  have he : (inner ℂ x x).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  simp only [progressOf, initialWeight, he, mul_one]

theorem progress_step {Basis W : Type} [Fintype Basis] [DecidableEq W]
    (before after : Fin (a + 1) → EuclideanSpace ℂ B) (k : Nat)
    (cuts : Basis → List Nat) (word : Basis → Fin (a + 1) → W)
    (X : Basis → Fin (a + 1) → ℝ)
    (hwidth : ∀ b, (cuts b).length ≤ k)
    (hcuts : ∀ b (i j : Fin (a + 1)),
      (¬ ∃ cut ∈ cuts b, min i.val j.val < cut ∧ cut ≤ max i.val j.val) → word b i = word b j)
    (hnorm : ∀ i, ∑ b, X b i ^ 2 = 1)
    (hlocal : ∀ i j,
      (inner ℂ (before i) (before j)).re - (inner ℂ (after i) (after j)).re ≤
        2 * ∑ b, if word b i ≠ word b j then X b i * X b j else 0) :
    progressOf before - progressOf after ≤ 2 * (Real.pi + 1) * Nat.clog 2 (k + 1) := by
  classical
  let N : ℝ := a + 1
  let C : ℝ := (Real.pi + 1) * Nat.clog 2 (k + 1)
  have hN : 0 < N := by dsimp only [N]; positivity
  let w := word
  have hmass : ∑ b, ∑ i : Fin (a + 1), X b i ^ 2 = N := by
    rw [Finset.sum_comm]
    simp [hnorm, N]
  have hle :
      (∑ i : Fin (a + 1), ∑ j : Fin (a + 1), kernel i.val j.val *
        ((inner ℂ (before i) (before j)).re -
          (inner ℂ (after i) (after j)).re)) ≤ 2 * C * N := by
    calc
      _ ≤ ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
          kernel i.val j.val * (2 * ∑ b, if w b i ≠ w b j then X b i * X b j else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hlocal i j) (kernel_nonneg _ _)
      _ = ∑ b, 2 * ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
          (if w b i ≠ w b j then kernel i.val j.val else 0) * X b i * X b j := by
        let f (i j : Fin (a + 1)) (b : Basis) :=
          (if w b i ≠ w b j then kernel i.val j.val else 0) * X b i * X b j
        calc
          _ = ∑ i : Fin (a + 1), ∑ j : Fin (a + 1), ∑ b, 2 * f i j b := by
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro b _
            by_cases hb : w b i ≠ w b j <;> simp [f, hb, mul_assoc, mul_comm, mul_left_comm]
          _ = ∑ i : Fin (a + 1), ∑ b, ∑ j : Fin (a + 1), 2 * f i j b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b, ∑ i : Fin (a + 1), ∑ j : Fin (a + 1), 2 * f i j b := Finset.sum_comm
          _ = _ := by simp only [Finset.mul_sum, f]
      _ ≤ ∑ b, 2 * (C * ∑ i : Fin (a + 1), X b i ^ 2) := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left
          (cut_word_quadratic (cuts b) (w b) (X b) k (hwidth b) (hcuts b)) (by norm_num)
      _ = _ := by simp only [← mul_assoc, ← Finset.mul_sum, hmass]
  unfold progressOf
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  apply (div_le_iff₀ hN).mpr
  simpa only [C, N, mul_assoc] using hle

theorem adversary_batch_progress (P : PhasePlan B a width) (t : Nat) :
    P.progress t - P.progress (t + 1) ≤ 2 * (Real.pi + 1) * Nat.clog 2 (width t + 1) := by
  let w (b : B) (i : Fin (a + 1)) := batchPhaseWord (P.cuts t b) i
  apply progress_step (P.state t) (P.state (t + 1)) (width t)
    (fun b => (P.cuts t b).map fun cut => cut.1.val) w (fun b i => ‖P.state t i b‖)
  · simpa only [List.length_map] using P.bounded t
  · intro b i j h
    exact batchWord_agrees_away (P.cuts t b) i j
      (fun ⟨cut, hm, hl, hr⟩ => h ⟨cut.1.val, List.mem_map_of_mem hm, hl, hr⟩)
  · intro i
    rw [← EuclideanSpace.norm_sq_eq, state_unit, one_pow]
  · intro i j
    have hfold (i : Fin (a + 1)) :
        P.state (t + 1) i = P.post t (phaseState (fun b => w b i) (P.state t i)) := rfl
    rw [hfold, hfold, LinearIsometry.inner_map_map]
    exact phase_inner_sub _ _ _ _

theorem progress_final_le (state : Fin (a + 1) → EuclideanSpace ℂ B) (c : ℝ)
    (hc : ∀ i j : Fin (a + 1), parityLabel i ≠ parityLabel j →
      (inner ℂ (state i) (state j)).re ≤ c) :
    progressOf state ≤ c * initialWeight a := by
  unfold progressOf initialWeight
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : i.val % 2 = j.val % 2
  · simp [kernel, he]
  · rw [mul_comm c]
    apply mul_le_mul_of_nonneg_left _ (kernel_nonneg _ _)
    apply hc
    intro hh
    have hmod (x : Fin (a + 1)) : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hiff : (parityLabel i = true) ↔ parityLabel j = true := by rw [hh]
    simp only [parityLabel, beq_iff_eq] at hiff
    omega

theorem lower_from_progress (progress : Nat → ℝ) (r : Nat) (c : ℝ)
    (hinit : progress 0 = initialWeight a) (hfinal : progress r ≤ c * initialWeight a)
    (hstep : ∀ t < r, progress t - progress (t + 1) ≤
      2 * (Real.pi + 1) * Nat.clog 2 (width t + 1)) :
    (∑ t ∈ Finset.range r, (Nat.clog 2 (width t + 1) : ℝ)) ≥
      (1 - c) * initialWeight a / (2 * (Real.pi + 1)) := by
  have htotal (s : Nat) (hs : s ≤ r) : progress 0 - progress s ≤ 2 * (Real.pi + 1) *
      ∑ t ∈ Finset.range s, (Nat.clog 2 (width t + 1) : ℝ) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih (Nat.le_of_succ_le hs), hstep s hs]
  have htot := htotal r le_rfl
  rw [hinit] at htot
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hfinal, htot]

theorem weighted_adversary_from_overlap (P : PhasePlan B a width) (r : Nat) (c : ℝ)
    (hc : ∀ i j : Fin (a + 1), parityLabel i ≠ parityLabel j →
      (inner ℂ (P.state r i) (P.state r j)).re ≤ c) :
    (∑ t ∈ Finset.range r, (Nat.clog 2 (width t + 1) : ℝ)) ≥
      (1 - c) * initialWeight a / (2 * (Real.pi + 1)) :=
  lower_from_progress P.progress r c (progress_initial P.initial P.unit_initial)
    (progress_final_le (P.state r) c hc) (fun t _ => adversary_batch_progress P t)

theorem parity_success_overlap (state : Fin (a + 1) → EuclideanSpace ℂ B)
    (hunit : ∀ i, ‖state i‖ = 1) (ε : ℝ)
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) (out : B → Bool)
    (hs : ∀ i, 1 - ε ≤ eventProbability (fun b => out b = parityLabel i) (state i)) :
    ∀ i j : Fin (a + 1), parityLabel i ≠ parityLabel j →
      (inner ℂ (state i) (state j)).re ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  intro i j hij
  let E : B → Prop := fun b => out b = parityLabel i
  have hEq : (fun b => out b = parityLabel j) = fun b => ¬ E b := by
    funext b
    apply propext
    dsimp only [E]
    generalize hi : parityLabel i = x at hij ⊢
    generalize hj : parityLabel j = y at hij ⊢
    cases x <;> cases y <;> cases out b <;> simp_all
  have hno : eventProbability E (state j) ≤ ε := by
    have hs' := hs j
    rw [hEq] at hs'
    have hc := eventProbability_compl_add E (state j) (hunit j)
    linarith only [hs', hc]
  exact (Complex.re_le_norm _).trans
    (measurement_inner_bound E _ _ (hunit i) (hunit j) ε hε hhalf (hs i) hno)

theorem phase_adversary_lower (P : PhasePlan B a width) (r : Nat) (ε : ℝ)
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) (out : B → Bool)
    (hs : ∀ i, 1 - ε ≤ eventProbability (fun b => out b = parityLabel i) (P.state r i)) :
    (∑ t ∈ Finset.range r, (Nat.clog 2 (width t + 1) : ℝ)) ≥
      (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1)) :=
  weighted_adversary_from_overlap P r _
    (parity_success_overlap (P.state r) (state_unit P r) ε hε hhalf out hs)

end OrderedAdversary

end NPOracle
