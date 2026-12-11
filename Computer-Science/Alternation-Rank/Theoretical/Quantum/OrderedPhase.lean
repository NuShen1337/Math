import Theoretical.Quantum.OrderedPhaseModel
import Theoretical.Machines.Core.FiniteSums
import Theoretical.Quantum.MeasurementOverlap
import Paper.RandomizedQuery

open scoped BigOperators

namespace NPOracle

variable {a : Nat}

private theorem threshold_flip_at_cut (cut : ThresholdPhase a) (i : Fin a)
    (hne : thresholdPhase cut i.castSucc ≠ thresholdPhase cut i.succ) :
    cut.1.val = i.val + 1 := by
  have hne' : (cut.2 && decide (cut.1.val ≤ i.val)) ≠
      (cut.2 && decide (cut.1.val ≤ i.val + 1)) := hne
  by_cases hl : cut.1.val ≤ i.val
  · have hr : cut.1.val ≤ i.val + 1 := by omega
    simp [hl, hr] at hne'
  · by_cases hr : cut.1.val ≤ i.val + 1
    · omega
    · simp [hl, hr] at hne'

private theorem threshold_at_most_one_change (cut : ThresholdPhase a) :
    wordChanges (thresholdPhase cut) ≤ 1 := by
  classical
  let P (i : Fin a) := thresholdPhase cut i.castSucc ≠ thresholdPhase cut i.succ
  let E := @Finset.filter (Fin a) P (fun _ => Classical.propDecidable _) Finset.univ
  have hcard : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have found {j} (hj : j ∈ E) : P j :=
      ((@Finset.mem_filter _ P (fun _ => Classical.propDecidable _) _ j).mp hj).2
    have hi' := threshold_flip_at_cut cut i (found hi)
    have hj' := threshold_flip_at_cut cut j (found hj)
    exact Fin.ext (by omega)
  have he : wordChanges (thresholdPhase cut) = E.card := by
    rw [wordChanges, total_eq_sum, Finset.card_eq_sum_ones]
    unfold E
    rw [Finset.sum_filter]
    rfl
  exact he ▸ hcard

private theorem xor_changes_le (f g : Fin (a + 1) → Bool) :
    wordChanges (fun i => Bool.xor (f i) (g i)) ≤ wordChanges f + wordChanges g := by
  simp only [wordChanges, total_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hf : f i.castSucc = f i.succ
  · by_cases hg : g i.castSucc = g i.succ
    · simp [indicator, hf, hg]
    · rw [indicator_false (not_not_intro hf), indicator_true hg, Nat.zero_add]
      unfold indicator
      split <;> omega
  · rw [indicator_true hf]
    unfold indicator
    split <;> omega

theorem batch_phase_changes_le (cuts : List (ThresholdPhase a)) :
    wordChanges (batchPhaseWord cuts) ≤ cuts.length := by
  induction cuts with
  | nil => simp [wordChanges, batchPhaseWord, indicator, total_zero]
  | cons cut cuts ih =>
    exact (xor_changes_le (thresholdPhase cut) (batchPhaseWord cuts)).trans
      (by simpa [Nat.add_comm] using add_le_add (threshold_at_most_one_change cut) ih)

private theorem word_changes_prefix_succ (w : Fin (a + 2) → Bool) :
    wordChanges w = wordChanges (fun i : Fin (a + 1) => w i.castSucc) +
      indicator (w (Fin.last a).castSucc ≠ w (Fin.last (a + 1))) 1 := by
  simp only [wordChanges, total_eq_sum]
  rw [Fin.sum_univ_castSucc]
  rfl

theorem word_changes_parity (w : Fin (a + 1) → Bool) :
    (decide (wordChanges w % 2 = 1) : Bool) = Bool.xor (w 0) (w (Fin.last a)) := by
  induction a with
  | zero => simp [wordChanges, total_eq_sum]
  | succ a ih =>
    rw [word_changes_prefix_succ]
    have hp := ih (fun i => w i.castSucc)
    change (decide (wordChanges (fun i : Fin (a + 1) => w i.castSucc) % 2 = 1) : Bool) =
      Bool.xor (w 0) (w (Fin.last a).castSucc) at hp
    generalize w 0 = first at hp ⊢
    generalize w (Fin.last a).castSucc = prev at hp ⊢
    generalize w (Fin.last (a + 1)) = last
    generalize wordChanges (fun i : Fin (a + 1) => w i.castSucc) = changes at hp ⊢
    cases first <;> cases prev <;> cases last <;> simp_all [indicator] <;> omega

section Quantum

variable {B : Type} [Fintype B]

theorem phase_state_norm (s : B → Bool) (x : EuclideanSpace ℂ B) :
    ‖phaseState s x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  change ‖if s b then -(x b) else x b‖ ^ 2 = _
  cases s b <;> simp

private noncomputable def changeMass (s t : B → Bool) (x : EuclideanSpace ℂ B) : ℝ :=
  ∑ b, ‖x b‖ ^ 2 * ((indicator (s b ≠ t b) 1 : Nat) : ℝ)

private theorem phase_dist_sq (s t : B → Bool) (x : EuclideanSpace ℂ B) :
    dist (phaseState s x) (phaseState t x) ^ 2 = 4 * changeMass s t x := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, changeMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change ‖(if s b then -(x b) else x b) - (if t b then -(x b) else x b)‖ ^ 2 = _
  cases s b <;> cases t b
  · simp [indicator]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show x b - -(x b) = (2 : ℂ) * x b by ring, norm_mul]
    norm_num [indicator, mul_pow]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show -(x b) - x b = -((2 : ℂ) * x b) by ring, norm_neg, norm_mul]
    norm_num [indicator, mul_pow]
  · simp [indicator]

private theorem sum_change_mass (words : B → Fin (a + 1) → Bool) (x : EuclideanSpace ℂ B) :
    ∑ i : Fin a, changeMass (fun b => words b i.castSucc) (fun b => words b i.succ) x =
      ∑ b, ‖x b‖ ^ 2 * (wordChanges (words b) : ℝ) := by
  simp only [changeMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [wordChanges, total_eq_sum, Nat.cast_sum, Finset.mul_sum]

private theorem total_twisted_change_mass (words : B → Fin (a + 1) → Bool)
    (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1) (m : Nat) (hword : ∀ b, wordChanges (words b) ≤ m) :
    (∑ i : Fin a, changeMass (fun b => words b i.castSucc) (fun b => words b i.succ) x) +
      changeMass (fun b => words b (Fin.last a)) (fun b => Bool.xor (decide (m % 2 = 1)) (words b 0)) x
        ≤ m := by
  classical
  have hcount (b : B) : wordChanges (words b) +
      indicator (words b (Fin.last a) ≠ Bool.xor (decide (m % 2 = 1)) (words b 0)) 1 ≤ m := by
    by_cases he : wordChanges (words b) = m
    · have hp := word_changes_parity (words b)
      rw [he] at hp
      rw [he, hp]
      generalize words b 0 = first
      generalize words b (Fin.last a) = last
      cases first <;> cases last <;> simp [indicator]
    · have hlt := lt_of_le_of_ne (hword b) he
      unfold indicator
      split <;> omega
  rw [sum_change_mass, changeMass, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ b, ‖x b‖ ^ 2 * (m : ℝ) := by
      apply Finset.sum_le_sum
      intro b _
      rw [← mul_add, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcount b)) (sq_nonneg _)
    _ = m := by rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hx, one_pow, one_mul]

private theorem phase_inner_re (s t : B → Bool) (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1) :
    (inner ℂ (phaseState s x) (phaseState t x)).re = 1 - 2 * changeMass s t x := by
  have hd := phase_dist_sq s t x
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), phase_state_norm, phase_state_norm, hx] at hd
  change 1 ^ 2 - 2 * (inner ℂ (phaseState s x) (phaseState t x)).re + 1 ^ 2 = _ at hd
  linarith only [hd]

omit [Fintype B] in
private theorem twisted_phase_state (twist : Bool) (s : B → Bool) (x : EuclideanSpace ℂ B) :
    phaseState (fun b => Bool.xor twist (s b)) x = if twist then -(phaseState s x) else phaseState s x := by
  cases twist <;> apply PiLp.ext <;> intro b <;> cases hs : s b <;> simp [phaseState, hs]

private theorem phase_words_even_lower (hodd : a % 2 = 1)
    (words : B → Fin (a + 1) → Bool) (m : Nat) (hword : ∀ b, wordChanges (words b) ≤ m)
    (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1) (c : ℝ)
    (overlap : ∀ i j, parityLabel i ≠ parityLabel j →
      |(inner ℂ (phaseState (fun b => words b i) x) (phaseState (fun b => words b j) x)).re| ≤ c) :
    (a + 1 : ℝ) * (1 - c) / 2 ≤ m := by
  have hmass (i : Fin a) : (1 - c) / 2 ≤
      changeMass (fun b => words b i.castSucc) (fun b => words b i.succ) x := by
    have hi := (abs_le.mp (overlap i.castSucc i.succ (parity_label_flips i))).2
    rw [phase_inner_re _ _ x hx] at hi
    linarith only [hi]
  have hend : parityLabel (Fin.last a) ≠ parityLabel (0 : Fin (a + 1)) := by
    simp [parityLabel, hodd]
  have htwist : (1 - c) / 2 ≤ changeMass (fun b => words b (Fin.last a))
      (fun b => Bool.xor (decide (m % 2 = 1)) (words b 0)) x := by
    have h := overlap (Fin.last a) 0 hend
    have he : |(inner ℂ (phaseState (fun b => words b (Fin.last a)) x)
        (phaseState (fun b => Bool.xor (decide (m % 2 = 1)) (words b 0)) x)).re| ≤ c := by
      rw [twisted_phase_state]
      split <;> simpa only [inner_neg_right, Complex.neg_re, abs_neg] using h
    have hle := (abs_le.mp he).2
    rw [phase_inner_re _ _ x hx] at hle
    linarith only [hle]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a))) (fun i _ => hmass i)
  have h := (add_le_add hsum htwist).trans (total_twisted_change_mass words x hx m hword)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

private theorem phase_words_lower (words : B → Fin (a + 1) → Bool) (m : Nat)
    (hword : ∀ b, wordChanges (words b) ≤ m) (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1)
    (c : ℝ) (overlap : ∀ i j, parityLabel i ≠ parityLabel j →
      |(inner ℂ (phaseState (fun b => words b i) x) (phaseState (fun b => words b j) x)).re| ≤ c) :
    ((2 * ((a + 1) / 2) : Nat) : ℝ) * (1 - c) / 2 ≤ m := by
  by_cases hodd : a % 2 = 1
  · have he : 2 * ((a + 1) / 2) = a + 1 := by omega
    simpa only [he, Nat.cast_add, Nat.cast_one] using phase_words_even_lower hodd words m hword x hx c overlap
  · cases a with
    | zero => simp
    | succ a =>
      have ha : a % 2 = 1 := by omega
      have he : 2 * ((a + 1 + 1) / 2) = a + 1 := by omega
      rw [he, Nat.cast_add, Nat.cast_one]
      refine phase_words_even_lower ha (fun b i => words b i.castSucc) m ?_ x hx c ?_
      · intro b
        have hb := hword b
        rw [word_changes_prefix_succ] at hb
        omega
      · intro i j hn
        exact overlap i.castSucc j.castSucc hn

/-- The ordered parity single-batch lower bound with error. The twisted closing
edge gives an even length of `2 * ceil(a / 2)`, including when the last rank is dropped. -/
theorem bounded_error_ordered_phase_queries (cuts : B → List (ThresholdPhase a)) (m : Nat)
    (hwidth : ∀ b, (cuts b).length ≤ m) (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1)
    (post : EuclideanSpace ℂ B → EuclideanSpace ℂ B) (hi : Isometry post) (hz : post 0 = 0)
    (event : B → Prop) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hc : ∀ i, let q := eventProbability event (post (phaseState (fun b => batchPhaseWord (cuts b) i) x))
      if parityLabel i then 1 - ε ≤ q else q ≤ ε) :
    ((2 * ((a + 1) / 2) : Nat) : ℝ) * (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 ≤ m := by
  let p (i : Fin (a + 1)) := phaseState (fun b => batchPhaseWord (cuts b) i) x
  have hu (i : Fin (a + 1)) : ‖p i‖ = 1 := (phase_state_norm _ _).trans hx
  have hunit (i : Fin (a + 1)) : ‖post (p i)‖ = 1 := by
    simpa only [hz, dist_zero_right, hu] using hi.dist_eq (p i) 0
  apply phase_words_lower (fun b => batchPhaseWord (cuts b)) m
    (fun b => (batch_phase_changes_le _).trans (hwidth b)) x hx
  intro i j hij
  have he : (inner ℂ (post (p i)) (post (p j))).re = (inner ℂ (p i) (p j)).re := by
    have hd := congrArg (fun r : ℝ => r ^ 2) (hi.dist_eq (p i) (p j))
    simp only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hunit, hu] at hd
    change 1 ^ 2 - 2 * (inner ℂ (post (p i)) (post (p j))).re + 1 ^ 2 =
      1 ^ 2 - 2 * (inner ℂ (p i) (p j)).re + 1 ^ 2 at hd
    linarith only [hd]
  change |(inner ℂ (p i) (p j)).re| ≤ _
  rw [← he]
  apply (Complex.abs_re_le_norm _).trans
  have hai := hc i
  have haj := hc j
  cases hl : parityLabel i <;> cases hr : parityLabel j
  · exact (hij (hl.trans hr.symm)).elim
  · rw [norm_inner_symm]
    exact measurement_inner_bound event _ _ (hunit j) (hunit i) ε hε hhalf
      (by simpa only [hr, ite_true] using haj) (by simpa only [hl, Bool.false_eq_true, ite_false] using hai)
  · exact measurement_inner_bound event _ _ (hunit i) (hunit j) ε hε hhalf
      (by simpa only [hl, ite_true] using hai) (by simpa only [hr, Bool.false_eq_true, ite_false] using haj)
  · exact (hij (hl.trans hr.symm)).elim

/-- The same necessary bound expressed in terms of worst-case success. -/
theorem ordered_phase_success_upper (ha : 0 < a) (cuts : B → List (ThresholdPhase a)) (m : Nat)
    (hwidth : ∀ b, (cuts b).length ≤ m) (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1)
    (post : EuclideanSpace ℂ B → EuclideanSpace ℂ B) (hi : Isometry post) (hz : post 0 = 0)
    (event : B → Prop) (p : ℝ) (hp : 1 / 2 ≤ p) (hp₁ : p ≤ 1)
    (hc : ∀ i, let q := eventProbability event (post (phaseState (fun b => batchPhaseWord (cuts b) i) x))
      if parityLabel i then p ≤ q else q ≤ 1 - p) :
    let L : ℝ := ((2 * ((a + 1) / 2) : Nat) : ℝ)
    (m : ℝ) ≤ L / 2 → p ≤ 1 / 2 + Real.sqrt ((m / L) * (1 - m / L)) := by
  dsimp only
  set L : ℝ := ((2 * ((a + 1) / 2) : Nat) : ℝ) with hL
  intro hm
  have hLpos : 0 < L := Nat.cast_pos.mpr (by omega)
  have hε := bounded_error_ordered_phase_queries cuts m hwidth x hx post hi hz event (1 - p)
    (by linarith only [hp₁]) (by linarith only [hp])
    (by simpa only [sub_sub_cancel] using hc)
  rw [sub_sub_cancel, ← hL] at hε
  have hr : 1 / 2 - m / L ≤ Real.sqrt ((1 - p) * p) := by
    have hdiv := (le_div_iff₀ hLpos).mpr (show (1 / 2 - Real.sqrt ((1 - p) * p)) * L ≤ m by
      nlinarith only [hε])
    linarith only [hdiv]
  have hs : (m : ℝ) / L ≤ 1 / 2 := (div_le_iff₀ hLpos).mpr (by linarith only [hm])
  have ht : (1 / 2 - (m : ℝ) / L) ^ 2 ≤ (1 - p) * p := by
    have hsq := (sq_le_sq₀ (by linarith only [hs]) (Real.sqrt_nonneg _)).mpr hr
    rwa [Real.sq_sqrt (mul_nonneg (by linarith only [hp₁]) (by linarith only [hp]))] at hsq
  have hu : (p - 1 / 2) ^ 2 ≤ (m / L) * (1 - m / L) := by nlinarith only [ht]
  have hv : p - 1 / 2 ≤ Real.sqrt ((m / L) * (1 - m / L)) := by
    apply (sq_le_sq₀ (by linarith only [hp]) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hLpos.le) (by linarith only [hs]))]
  linarith only [hv]

/-- Exact ordered parity in one phase batch requires at least ceil(a/2)
queries. The workspace may be entangled with the query registers. -/
theorem exact_ordered_phase_queries (cuts : B → List (ThresholdPhase a)) (m : Nat)
    (hwidth : ∀ b, (cuts b).length ≤ m) (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1)
    (post : EuclideanSpace ℂ B → EuclideanSpace ℂ B) (hi : Isometry post) (hz : post 0 = 0)
    (event : B → Prop)
    (hc : ∀ i, eventProbability event (post (phaseState (fun b => batchPhaseWord (cuts b) i) x)) =
      if parityLabel i then 1 else 0) :
    (a + 1) / 2 ≤ m := by
  have h := bounded_error_ordered_phase_queries cuts m hwidth x hx post hi hz event 0 (by norm_num)
    (by norm_num) (fun i => by dsimp only; rw [hc i]; split <;> norm_num)
  norm_num [Nat.cast_mul] at h
  exact h

end Quantum

end NPOracle
