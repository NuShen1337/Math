import Theoretical.Quantum.CoherentBatch

open scoped BigOperators

namespace NPOracle

variable {B : Type} [Fintype B]

theorem eventProbability_nonneg (event : B → Prop) (x : EuclideanSpace ℂ B) :
    0 ≤ eventProbability event x := by
  classical
  apply Finset.sum_nonneg
  intro i _
  by_cases h : event i <;> simp [h]

theorem eventProbability_le_one (event : B → Prop) (x : EuclideanSpace ℂ B)
    (hx : ‖x‖ = 1) : eventProbability event x ≤ 1 := by
  classical
  calc
    _ ≤ ∑ i, ‖x i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : event i <;> simp [h]
    _ = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]

/-- Born probabilities of any event differ by at most the Euclidean distance
between the two normalized pure states. -/
theorem eventProbability_dist (event : B → Prop) (x y : EuclideanSpace ℂ B)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |eventProbability event x - eventProbability event y| ≤ dist x y := by
  classical
  let s (i : B) : ℝ := if event i then 1 else -1
  let d (i : B) := ‖x i - y i‖
  let w (i : B) := ‖x i‖ + ‖y i‖
  have hx' : ∑ i, ‖x i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  have hy' : ∑ i, ‖y i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hy, one_pow]
  have hs (v : EuclideanSpace ℂ B) :
      ∑ i, s i * ‖v i‖ ^ 2 = 2 * eventProbability event v - ∑ i, ‖v i‖ ^ 2 := by
    unfold eventProbability
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : event i
    · simp [s, hi]
      ring
    · simp [s, hi]
  have he : 2 * (eventProbability event x - eventProbability event y) =
      ∑ i, s i * (‖x i‖ ^ 2 - ‖y i‖ ^ 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hs, hs, hx', hy']
    ring
  have hw : ∑ i, w i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * ‖x i‖ ^ 2 + 2 * ‖y i‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [w]
        nlinarith only [sq_nonneg (‖x i‖ - ‖y i‖)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx', hy']; norm_num
  have hd : ∑ i, d i ^ 2 = dist x y ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    rfl
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d w
  have hnorm : (∑ i, d i * w i) ^ 2 ≤ (2 * dist x y) ^ 2 := by
    apply hc.trans
    rw [hd]
    calc
      _ ≤ dist x y ^ 2 * 4 := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = _ := by ring
  have ht : ∑ i, d i * w i ≤ 2 * dist x y := by
    exact le_of_sq_le_sq hnorm (by positivity)
  have habs : |∑ i, s i * (‖x i‖ ^ 2 - ‖y i‖ ^ 2)| ≤ ∑ i, d i * w i := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have hsign : |s i| = 1 := by by_cases h : event i <;> simp [s, h]
    have hwi : 0 ≤ w i := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [abs_mul, hsign, one_mul, sq_sub_sq, abs_mul, abs_of_nonneg hwi]
    rw [mul_comm (w i)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (x i) (y i)) hwi
  rw [← he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  linarith only [habs, ht]

theorem mean_event_probability_dist {Ω : Type} [Fintype Ω]
    (event : B → Prop) (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (x y : Ω → EuclideanSpace ℂ B) (hx : ∀ z, ‖x z‖ = 1) (hy : ∀ z, ‖y z‖ = 1) :
    |(∑ z, prior z * eventProbability event (x z)) -
      (∑ z, prior z * eventProbability event (y z))| ≤ ∑ z, prior z * dist (x z) (y z) := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hp z)]
  exact mul_le_mul_of_nonneg_left (eventProbability_dist event _ _ (hx z) (hy z)) (hp z)

theorem eventProbability_compl_add (event : B → Prop) (x : EuclideanSpace ℂ B)
    (hx : ‖x‖ = 1) :
    eventProbability event x + eventProbability (fun b => ¬ event b) x = 1 := by
  classical
  unfold eventProbability
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ b, ‖x b‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : event b <;> simp [hb]
    _ = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]

private theorem coordinate_zero_of_event_zero (event : B → Prop) (x : EuclideanSpace ℂ B)
    (h : eventProbability event x = 0) (b : B) (hb : event b) : x b = 0 := by
  classical
  have hl := Finset.single_le_sum (s := Finset.univ) (a := b)
    (f := fun b => @ite ℝ (event b) (Classical.propDecidable _) (‖x b‖ ^ 2) 0)
    (fun b _ => by by_cases he : event b <;> simp [he]) (Finset.mem_univ b)
  change (@ite ℝ (event b) (Classical.propDecidable _) (‖x b‖ ^ 2) 0) ≤
    eventProbability event x at hl
  rw [ite_eq_left hb, h] at hl
  have hz : ‖x b‖ = 0 := by nlinarith only [hl, norm_nonneg (x b)]
  exact norm_eq_zero.mp hz

/-- A measurement that separates two unit states with certainty forces
disjoint measured support, hence squared distance exactly two. -/
theorem dist_sq_of_certain_event (event : B → Prop) (x y : EuclideanSpace ℂ B)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxevent : eventProbability event x = 1) (hyevent : eventProbability event y = 0) :
    dist x y ^ 2 = 2 := by
  classical
  have hcomp := eventProbability_compl_add event x hx
  rw [hxevent] at hcomp
  have hzero : eventProbability (fun b => ¬ event b) x = 0 := by linarith only [hcomp]
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ b, (‖x b‖ ^ 2 + ‖y b‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro b _
      change ‖x b - y b‖ ^ 2 = _
      by_cases hb : event b
      · simp [coordinate_zero_of_event_zero event y hyevent b hb]
      · simp [coordinate_zero_of_event_zero (fun b => ¬ event b) x hzero b hb]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
        hx, hy]
      norm_num

theorem event_probability_prefix_hybrid {Ω : Type} [Fintype Ω]
    (original simulate : Nat → Ω → EuclideanSpace ℂ B → EuclideanSpace ℂ B)
    (start : Ω → EuclideanSpace ℂ B) (event : B → Prop) (prior : Ω → ℝ)
    (prior_nonneg : ∀ z, 0 ≤ prior z) (prior_total : ∑ z, prior z = 1)
    (start_unit : ∀ z, ‖start z‖ = 1)
    (original_unit : ∀ k z x, ‖x‖ = 1 → ‖original k z x‖ = 1)
    (simulate_unit : ∀ k z x, ‖x‖ = 1 → ‖simulate k z x‖ = 1)
    (simulate_contract : ∀ k z x y, dist (simulate k z x) (simulate k z y) ≤ dist x y)
    (error : Nat → ℝ)
    (localError : ∀ k, ∑ z, prior z * dist
      (original k z (runPrefix original start k z))
      (simulate k z (runPrefix original start k z)) ≤ error k) (stages : Nat) :
    |(∑ z, prior z * eventProbability event (runPrefix original start stages z)) -
      (∑ z, prior z * eventProbability event (runPrefix simulate start stages z))| ≤
      min 1 (∑ k ∈ Finset.range stages, error k) := by
  have norm_prefix (step : Nat → Ω → EuclideanSpace ℂ B → EuclideanSpace ℂ B)
      (norm_step : ∀ k z x, ‖x‖ = 1 → ‖step k z x‖ = 1) (i : Nat) (z : Ω) :
      ‖runPrefix step start i z‖ = 1 := by
    induction i with
    | zero => exact start_unit z
    | succ i ih => exact norm_step i z _ ih
  have hx := norm_prefix original original_unit stages
  have hy := norm_prefix simulate simulate_unit stages
  have mem_interval (f : Ω → EuclideanSpace ℂ B) (hf : ∀ z, ‖f z‖ = 1) :
      0 ≤ ∑ z, prior z * eventProbability event (f z) ∧
        (∑ z, prior z * eventProbability event (f z)) ≤ 1 := by
    constructor
    · exact Finset.sum_nonneg (fun z _ => mul_nonneg (prior_nonneg z) (eventProbability_nonneg _ _))
    · calc
        _ ≤ ∑ z, prior z * 1 := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (eventProbability_le_one _ _ (hf z)) (prior_nonneg z)
        _ = 1 := by simpa using prior_total
  have horig := mem_interval (runPrefix original start stages) hx
  have hsim := mem_interval (runPrefix simulate start stages) hy
  apply le_min
  · rw [abs_le]
    constructor <;> linarith [horig.1, horig.2, hsim.1, hsim.2]
  · exact (mean_event_probability_dist event prior prior_nonneg _ _ hx hy).trans
      (original_prefix_hybrid original simulate start prior prior_nonneg error
        simulate_contract localError stages)

end NPOracle
