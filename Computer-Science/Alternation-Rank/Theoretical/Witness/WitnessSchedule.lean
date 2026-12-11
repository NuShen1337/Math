import Theoretical.Witness.WitnessQuantum
import Theoretical.Witness.WitnessScheduleModel

open scoped BigOperators

namespace NPOracle

variable {B : Type} [Fintype B] {labels marks : Nat}

namespace WitnessBatch

theorem dist_applyAnswers (batch : WitnessBatch B labels marks) (a₁ a₂ : batch.Address → Bool)
    (x y : EuclideanSpace ℂ B) :
    dist (batch.applyAnswers a₁ x) (batch.applyAnswers a₂ y) =
      dist (basisPermutation (batchPermutation a₁) (basisRelabel batch.layout x))
        (basisPermutation (batchPermutation a₂) (basisRelabel batch.layout y)) :=
  (basisRelabel_isometry batch.layout.symm).dist_eq _ _

theorem applyAnswers_isometry (batch : WitnessBatch B labels marks)
    (answer : batch.Address → Bool) : Isometry (batch.applyAnswers answer) :=
  (basisRelabel_isometry batch.layout.symm).comp
    ((basisRelabel_isometry (batchPermutation answer)).comp (basisRelabel_isometry batch.layout))

theorem applyAnswers_norm (batch : WitnessBatch B labels marks)
    (answer : batch.Address → Bool) (x : EuclideanSpace ℂ B) :
    ‖batch.applyAnswers answer x‖ = ‖x‖ := by
  simp only [applyAnswers, basisRelabel_norm]

end WitnessBatch

namespace WitnessSchedule

variable {S : Type}

theorem post_norm (schedule : WitnessSchedule B labels marks) (i : Nat) (x : EuclideanSpace ℂ B) :
    ‖schedule.post i x‖ = ‖x‖ := by
  simpa only [schedule.post_zero, dist_zero_right] using (schedule.post_isometry i).dist_eq x 0

theorem original_norm (schedule : WitnessSchedule B labels marks) (active : Fin labels → Prop)
    (i : Nat) (z : Witnesses labels marks) (x : EuclideanSpace ℂ B) :
    ‖schedule.original active i z x‖ = ‖x‖ := by
  simp only [original, post_norm, WitnessBatch.applyAnswers_norm]

theorem simulate_norm (schedule : WitnessSchedule B labels marks) (le : S → S → Prop)
    (active : S → Fin labels → Prop) (F : S)
    (i : Nat) (z : Witnesses labels marks) (x : EuclideanSpace ℂ B) :
    ‖schedule.simulate le active F i z x‖ = ‖x‖ := by
  simp only [simulate, post_norm, WitnessBatch.applyAnswers_norm]

theorem replacement_monotone (schedule : WitnessSchedule B labels marks) {le : S → S → Prop}
    (htrans : ∀ {F H J}, le F H → le H J → le F J) (active : S → Fin labels → Prop)
    (i : Nat) (z : Witnesses labels marks) (a : (schedule.batch i).Address)
    {F H : S} (hle : le F H)
    (hyes : ((schedule.batch i).question a).monotoneAnswer le active F z = true) :
    ((schedule.batch i).question a).monotoneAnswer le active H z = true :=
  WitnessQuestion.monotone_answer_of_le (le := le) htrans active hle z _ hyes

theorem original_prestate_eq (schedule : WitnessSchedule B labels marks) (active : Fin labels → Prop)
    (i : Nat) (z₀ : Witnesses labels marks) (z : ObservedWitnesses active z₀) :
    runPrefix (schedule.original active) (fun _ => schedule.initial) i z.val =
      runPrefix (schedule.original active) (fun _ => schedule.initial) i z₀ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [runPrefix, ih, original, WitnessQuestion.answer_eq_of_observation z.property]

theorem original_prestate_unit (schedule : WitnessSchedule B labels marks) (active : Fin labels → Prop)
    (i : Nat) (z : Witnesses labels marks) :
    ‖runPrefix (schedule.original active) (fun _ => schedule.initial) i z‖ = 1 := by
  induction i with
  | zero => exact schedule.initial_unit
  | succ i ih => simpa only [runPrefix, original_norm] using ih

theorem stage_error (schedule : WitnessSchedule B labels marks)
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i) (F : S) (hmarks : 0 < marks)
    (i : Nat) :
    let x z := runPrefix (schedule.original (active F)) (fun _ => schedule.initial) i z
    ∑ z, uniformPrior _ z * dist (schedule.original (active F) i z (x z))
      (schedule.simulate le active F i z (x z))
      ≤ 2 * Real.sqrt ((schedule.batch i).width * ((schedule.batch i).budget : ℝ) / marks) := by
  dsimp only
  apply lift_observed_average (active F) hmarks
  intro z₀
  let batch := schedule.batch i
  let x := runPrefix (schedule.original (active F)) (fun _ => schedule.initial) i z₀
  have hx : ‖basisRelabel batch.layout x‖ = 1 := by
    rw [basisRelabel_norm]
    exact schedule.original_prestate_unit (active F) i z₀
  have hbatch := observed_witness_batch_dist (le := le) (active := active)
    hrefl hm F z₀ hmarks batch.question batch.budget batch.bounded (basisRelabel batch.layout x) hx
  refine le_trans ?_ hbatch
  apply Finset.sum_le_sum
  intro z _
  rw [schedule.original_prestate_eq (active F) i z₀ z]
  simp only [original, simulate, (schedule.post_isometry i).dist_eq, WitnessBatch.dist_applyAnswers,
    WitnessQuestion.answer_eq_of_observation z.property]
  exact le_rfl

/-- A hidden-witness hybrid in the fixed-schedule model, with the error sum
computed using the width and test budget of each batch. -/
theorem event_error (schedule : WitnessSchedule B labels marks)
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i) (F : S) (hmarks : 0 < marks)
    (stages : Nat) (event : B → Prop) :
    let prior := uniformPrior (Witnesses labels marks)
    let x := runPrefix (schedule.original (active F)) (fun _ => schedule.initial) stages
    let y := runPrefix (schedule.simulate le active F) (fun _ => schedule.initial) stages
    |(∑ z, prior z * eventProbability event (x z)) - (∑ z, prior z * eventProbability event (y z))| ≤
      min 1 (∑ i ∈ Finset.range stages,
        2 * Real.sqrt ((schedule.batch i).width * ((schedule.batch i).budget : ℝ) / marks)) := by
  have : Nonempty (Witnesses labels marks) := ⟨fun _ => ⟨0, hmarks⟩⟩
  apply event_probability_prefix_hybrid (prior_nonneg := uniformPrior_nonneg)
    (prior_total := uniformPrior_total _) (start_unit := fun _ => schedule.initial_unit)
  · intro i z x hx
    rw [schedule.original_norm, hx]
  · intro i z x hx
    rw [schedule.simulate_norm, hx]
  · intro i z x y
    rw [simulate, simulate, (schedule.post_isometry i).dist_eq,
      ((schedule.batch i).applyAnswers_isometry _).dist_eq]
  · exact schedule.stage_error (le := le) (active := active) hrefl hm F hmarks

private theorem sqrt_width_sum (s : Finset Nat) (width : Nat → Nat) (tests : Nat) :
    ∑ i ∈ s, Real.sqrt ((width i : ℝ) * tests / marks) ≤
      Real.sqrt ((s.card : ℝ) * (∑ i ∈ s, (width i : ℝ)) * tests / marks) := by
  have hpos (i : Nat) : 0 ≤ (width i : ℝ) * tests / marks := by positivity
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  have hsum : 0 ≤ ∑ i ∈ s, (width i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hsum)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt ((width i : ℝ) * tests / marks)) (fun _ => (1 : ℝ))
  calc
    _ ≤ (∑ i ∈ s, (Real.sqrt ((width i : ℝ) * tests / marks)) ^ 2) *
        (∑ _ ∈ s, (1 : ℝ) ^ 2) := by simpa using hc
    _ = _ := by
      simp_rw [Real.sq_sqrt (hpos _), one_pow]
      rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      ring

/-- Separate the NP batches from direct membership calls. Cauchy--Schwarz
charges the NP batches by their total width and the direct calls individually. -/
theorem schedule_error_budget (schedule : WitnessSchedule B labels marks)
    (np direct : Finset Nat) (hne : Disjoint np direct) (tests : Nat)
    (hnp : ∀ i ∈ np, (schedule.batch i).budget ≤ tests)
    (hwidth : ∀ i ∈ direct, (schedule.batch i).width ≤ 1)
    (hdirect : ∀ i ∈ direct, (schedule.batch i).budget ≤ 1) :
    (∑ i ∈ np ∪ direct,
        2 * Real.sqrt ((schedule.batch i).width * ((schedule.batch i).budget : ℝ) / marks)) ≤
      2 * Real.sqrt ((np.card : ℝ) * (∑ i ∈ np, ((schedule.batch i).width : ℝ)) * tests / marks) +
        2 * direct.card * Real.sqrt (1 / (marks : ℝ)) := by
  rw [Finset.sum_union hne]
  apply add_le_add
  · calc
      _ ≤ ∑ i ∈ np, 2 * Real.sqrt (((schedule.batch i).width : ℝ) * tests / marks) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hnp i hi)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sqrt_width_sum np (fun i => (schedule.batch i).width) tests)
          (by norm_num)
  · calc
      _ ≤ ∑ _ ∈ direct, 2 * Real.sqrt (1 / (marks : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.sqrt_le_sqrt
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        simpa only [one_mul] using
          (mul_le_mul (show ((schedule.batch i).width : ℝ) ≤ 1 by exact_mod_cast hwidth i hi)
            (show ((schedule.batch i).budget : ℝ) ≤ 1 by exact_mod_cast hdirect i hi)
            (Nat.cast_nonneg _) (by norm_num))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end WitnessSchedule

end NPOracle
