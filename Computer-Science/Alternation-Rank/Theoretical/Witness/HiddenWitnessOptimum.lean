import Theoretical.Witness.HiddenWitnessOptimumModel
import Theoretical.Witness.QuantumLayer
import Theoretical.Quantum.FiniteSchedulePurification

open scoped BigOperators

namespace NPOracle

namespace WitnessSchedule

open QuantumQuery OrderedGramSDP

variable {B : Type} [Fintype B] {a marks : Nat}

/-- Minimax transfer after averaging over marks, for the ordered family.
The abstract circuit uses the same schedule with designated direct stages free. -/
theorem ordered_minimax_transfer (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (r : Nat) (hmarks : 0 < marks) (p : ℝ)
    (post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (hpost : ∀ t x, post t x = schedule.post t x)
    (hs : ∀ i : Fin (a + 1), p ≤ ∑ z, uniformPrior _ z * schedule.orderedSuccess r out i z) :
    LinearBitAchieves a (schedule.paidWidth direct) r (p - schedule.replacementLoss r) := by
  classical
  let W := Witnesses a marks
  let _ : Nonempty W := ⟨fun _ => ⟨0, hmarks⟩⟩
  choose gates hgates using fun z : W => orderedPlan_linear_post schedule direct out z post hpost
  obtain ⟨D, finite, Q, ⟨gate, hgate⟩, hQ⟩ := purify_finite_bit_schedules
    (B := fun _ : W => B) (fun _ => r) (fun _ => schedule.paidWidth direct)
    (fun _ => le_rfl) (fun _ _ _ => le_rfl) (orderedPlan schedule direct out) gates
    (fun z t _ x => hgates z t x) (uniformPrior W) uniformPrior_nonneg (uniformPrior_total W)
  refine ⟨D, finite, Q, ⟨gate, fun t _ x => hgate t x⟩, fun i => ?_⟩
  have h := orderedPlan_success schedule direct hdir out r hmarks
    (p - schedule.replacementLoss r) i (by simpa only [sub_add_cancel] using hs i)
  rw [hQ i (parityLabel i)]
  exact h

end WitnessSchedule

namespace OrderedWitness

open QuantumQuery OrderedGramSDP

variable {a marks r tests directBudget : Nat} {width : Nat → Nat} {p : ℝ}

/-- Every ordered threshold plan has a genuine one-test nondeterministic
implementation whose success probabilities agree for every fixed mark tuple. -/
theorem hidden_achieves_of_linear_bit (htests : 1 ≤ tests)
    (h : LinearBitAchieves a width r p) : HiddenAchieves a marks width r tests directBudget p := by
  obtain ⟨B, finite, P, ⟨gate, hgate⟩, hP⟩ := h
  let _ : Fintype B := finite
  let b (t : Nat) : WitnessBatch B a marks :=
    { Address := (P.batch t).Label
      Workspace := (P.batch t).Work
      width := stoppedWidth width r t
      layout := (P.batch t).layout
      question u := threshold ((P.batch t).key u).val
      budget := 1
      bounded := fun _ => le_rfl }
  let S : WitnessSchedule B a marks :=
    { initial := P.initial
      initial_unit := P.initial_unit
      batch := b
      post := fun t x => gate t x
      post_isometry t := (gate t).isometry
      post_zero t := (gate t).map_zero }
  have hstate (i : Fin (a + 1)) (z : Witnesses a marks) (t : Nat) (ht : t ≤ r) :
      runPrefix (S.original (active i)) (fun _ => S.initial) t z = P.state t (thresholdAnswer i) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < r := ht
      change gate t ((b t).applyAnswers
        (fun u => (threshold ((P.batch t).key u).val).answer (active i) z)
        (runPrefix (S.original (active i)) (fun _ => S.initial) t z)) = _
      rw [ih ht'.le]
      simp only [threshold_answer, hgate t ht']
      rfl
  refine ⟨B, finite, S, fun _ => false, P.output, gate, fun _ _ => rfl,
    fun t ht => ?_, by simp, fun _ _ _ => htests, by simp, fun i z => ?_⟩
  · simp [WitnessSchedule.paidWidth, S, b, stoppedWidth, ht]
  · change p ≤ eventProbability _ (runPrefix (S.original (active i)) (fun _ => S.initial) r z)
    rw [hstate i z r le_rfl]
    exact hP i

private theorem replacement_loss_le {B : Type} [Fintype B] (S : WitnessSchedule B a marks)
    (direct : Nat → Bool)
    (hwidth : ∀ t < r, S.paidWidth direct t = width t)
    (hdir : ∀ t < r, direct t = true → (S.batch t).width ≤ 1 ∧ (S.batch t).budget ≤ 1)
    (hnp : ∀ t < r, direct t = false → (S.batch t).budget ≤ tests)
    (hcount : ((Finset.range r).filter fun t => direct t = true).card ≤ directBudget) :
    S.replacementLoss r ≤ hiddenReplacementLoss marks width r tests directBudget := by
  let cost : ℝ := 2 * Real.sqrt (1 / (marks : ℝ))
  have hcost : 0 ≤ cost := by dsimp [cost]; positivity
  calc
    _ ≤ ∑ t ∈ Finset.range r, (2 * Real.sqrt ((width t : ℝ) * tests / marks) +
        if direct t then cost else 0) := by
      apply Finset.sum_le_sum
      intro t ht
      have htr := Finset.mem_range.mp ht
      cases hd : direct t
      · have he : (S.batch t).width = width t := by
          simpa [WitnessSchedule.paidWidth, hd] using hwidth t htr
        simp only [Bool.false_eq_true, ite_false, add_zero, he]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hnp t htr hd) (by positivity)) (by positivity))
      · have he : width t = 0 := by simpa [WitnessSchedule.paidWidth, hd] using (hwidth t htr).symm
        obtain ⟨hbw, hbt⟩ := hdir t htr hd
        simp only [ite_true, he, Nat.cast_zero, zero_mul, zero_div, Real.sqrt_zero, mul_zero, zero_add, cost]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.sqrt_le_sqrt
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hbw' : ((S.batch t).width : ℝ) ≤ 1 := by exact_mod_cast hbw
        have hbt' : ((S.batch t).budget : ℝ) ≤ 1 := by exact_mod_cast hbt
        simpa only [one_mul] using mul_le_mul hbw' hbt' (by positivity) (by norm_num)
    _ = (∑ t ∈ Finset.range r, 2 * Real.sqrt ((width t : ℝ) * tests / marks)) +
        (((Finset.range r).filter fun t => direct t = true).card : ℝ) * cost := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ _ := by
      unfold hiddenReplacementLoss
      rw [mul_comm (2 : ℝ), mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hcost) _

/-- Genuine hidden-witness success is transferable to the exact abstract
fixed schedule, at the quantified loss of replacing hidden membership. -/
theorem linear_bit_achieves_of_hidden (hmarks : 0 < marks)
    (h : HiddenAchieves a marks width r tests directBudget p) :
    LinearBitAchieves a width r (p - hiddenReplacementLoss marks width r tests directBudget) := by
  obtain ⟨B, finite, S, direct, out, gate, hgate, hwidth, hdir, hnp, hcount, hp⟩ := h
  let _ : Fintype B := finite
  let activeDirect (t : Nat) := if t < r then direct t else false
  have hmarked : S.DirectStages activeDirect := by
    intro t ht z i u
    by_cases htr : t < r
    · have hd : direct t = true := by simpa [activeDirect, htr] using ht
      obtain ⟨addr, haddr⟩ := (hdir t htr hd).2.2 u
      rw [haddr]
      rfl
    · simp [activeDirect, htr] at ht
  let _ : Nonempty (Witnesses a marks) := ⟨fun _ => ⟨0, hmarks⟩⟩
  have haverage (i : Fin (a + 1)) : p ≤ ∑ z, uniformPrior _ z * S.orderedSuccess r out i z := by
    calc
      _ = ∑ z : Witnesses a marks, uniformPrior _ z * p := by
        rw [← Finset.sum_mul, uniformPrior_total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hp i z) (uniformPrior_nonneg _)
  have hcompare := S.ordered_minimax_transfer activeDirect hmarked out r hmarks p gate hgate haverage
  have hcap := replacement_loss_le S direct hwidth (fun t ht hd => ⟨(hdir t ht hd).1, (hdir t ht hd).2.1⟩)
    hnp hcount
  apply phase_achieves_iff_linear_bit.mp
  apply phase_achieves_schedule_mono (left := S.paidWidth activeDirect)
    (fun t ht => by simpa [WitnessSchedule.paidWidth, activeDirect, ht] using (hwidth t ht).le)
  obtain ⟨C, fC, Q, readout, hQ⟩ := phase_achieves_iff_linear_bit.mpr hcompare
  exact ⟨C, fC, Q, readout, fun i => (sub_le_sub_left hcap p).trans (hQ i)⟩

private theorem hidden_achieves_le_one (hmarks : 0 < marks)
    (h : HiddenAchieves a marks width r tests directBudget p) : p ≤ 1 := by
  obtain ⟨B, finite, S, _, out, _, _, _, _, _, _, hp⟩ := h
  let _ : Fintype B := finite
  let z : Witnesses a marks := fun _ => ⟨0, hmarks⟩
  exact (hp 0 z).trans (eventProbability_le_one _ _ (S.original_prestate_unit (active 0) r z))

/-- M6. The true hidden-witness optimum is within the replacement loss of
the attained abstract optimum, for every fixed finite schedule. -/
theorem hidden_optimum_compare {a marks r tests directBudget : Nat} {width : Nat → Nat}
    (hmarks : 0 < marks) (htests : 1 ≤ tests) :
    ∃ abstractBest : ℝ, (∀ q, LinearBitAchieves a width r q ↔ q ≤ abstractBest) ∧
      abstractBest ≤ hiddenOptimum a marks width r tests directBudget ∧
      hiddenOptimum a marks width r tests directBudget ≤
        min 1 (abstractBest + hiddenReplacementLoss marks width r tests directBudget) := by
  obtain ⟨best, hbest, hopt⟩ := gram_sdp_attains (a := a) (width := width) (r := r)
  have hfit : HiddenAchieves a marks width r tests directBudget best :=
    hidden_achieves_of_linear_bit htests (gram_sdp_iff_linear_bit.mp hbest)
  have hbdd : BddAbove {q | HiddenAchieves a marks width r tests directBudget q} :=
    ⟨1, fun _ hq => hidden_achieves_le_one hmarks hq⟩
  refine ⟨best, fun q => gram_sdp_iff_linear_bit.symm.trans (hopt q),
    le_csSup hbdd hfit, csSup_le ⟨best, hfit⟩ ?_⟩
  intro q hq
  apply le_min (hidden_achieves_le_one hmarks hq)
  have ha := (hopt _).mp (gram_sdp_iff_linear_bit.mpr (linear_bit_achieves_of_hidden hmarks hq))
  linarith

end OrderedWitness

end NPOracle
