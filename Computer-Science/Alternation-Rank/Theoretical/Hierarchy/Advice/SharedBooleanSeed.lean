import Theoretical.Hierarchy.Toda.TodaQuantifierStepModel
import Theoretical.Hierarchy.Advice.OracleAmplification

namespace NPOracle.TodaExistential

open ParityIsolation

private theorem majority_bad_event {Seed : Type} {k : Nat} (f : Seed → Bool) (truth : Bool) (tape : Fin (2 * k) → Seed) :
    majority (fun i => f (tape i)) ≠ truth → k ≤ repetitionErrors (fun s => f s ≠ truth) tape := by
  classical
  intro bad
  cases truth with
  | false =>
    have yes : majority (fun i => f (tape i)) = true := by cases h : majority _ <;> simp_all
    have count := of_decide_eq_true yes
    change k < ∑ i, if f (tape i) then 1 else 0 at count
    exact count.le.trans_eq (Finset.sum_congr rfl fun i _ => by cases he : f (tape i) <;> simp [indicator, he])
  | true =>
    have no : majority (fun i => f (tape i)) = false := by cases h : majority _ <;> simp_all
    have count := of_decide_eq_false no
    change ¬k < ∑ i, if f (tape i) then 1 else 0 at count
    have total : (∑ i, if f (tape i) then 1 else 0) + repetitionErrors (fun s => f s ≠ true) tape = 2 * k := by
      rw [repetitionErrors, ← Finset.sum_add_distrib]
      calc
        _ = ∑ _ : Fin (2 * k), 1 := Finset.sum_congr rfl fun i _ => by cases f (tape i) <;> simp [indicator]
        _ = _ := by simp
    omega

private theorem small_point_error {Seed : Type} [Fintype Seed] (width : Nat) (f : Seed → Bool) (truth : Bool)
    (h : 3 * eventCount Seed (fun s => f s ≠ truth) ≤ Fintype.card Seed) :
    (16 * 2 ^ width) * eventCount (AmplifiedSeed Seed width) (fun t => majority (fun j => f (t j)) ≠ truth) ≤
      Fintype.card (AmplifiedSeed Seed width) := by
  have mass := independent_majority_failure (fun s => f s ≠ truth) (rounds width) h
  have subset := eventCount_mono (α := AmplifiedSeed Seed width) (majority_bad_event f truth)
  let Ω := AmplifiedSeed Seed width
  have card : (Fintype.card Ω : ℝ) = (Fintype.card Seed : ℝ) ^ (2 * rounds width) := by simp [Ω, Nat.cast_pow]
  have exp : (8 / 9 : ℝ) ^ rounds width ≤ (1 / 2 : ℝ) ^ (width + 4) := by
    rw [rounds, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have bound : (eventCount Ω (fun t => majority (fun i => f (t i)) ≠ truth) : ℝ) ≤
      (1 / 2 : ℝ) ^ (width + 4) * Fintype.card Ω := by
    rw [card]
    exact (Nat.cast_le.mpr subset).trans (mass.trans (mul_le_mul_of_nonneg_right exp (by positivity)))
  have cancel : (16 * 2 ^ width : ℝ) * (1 / 2 : ℝ) ^ (width + 4) = 1 := by
    rw [pow_add]
    calc
      _ = (16 * (1 / 2 : ℝ) ^ 4) * (2 ^ width * (1 / 2 : ℝ) ^ width) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have weighted := mul_le_mul_of_nonneg_left bound (by positivity : (0 : ℝ) ≤ 16 * 2 ^ width)
  rw [← mul_assoc, cancel, one_mul] at weighted
  exact_mod_cast weighted

/-- Amplified responses use a shared tuple of seeds. The union of the
errors on all `2^n` arguments has mass less than the margin needed by the
two isolation passes, independently of the way a response is computed. -/
theorem majority_simultaneous {Seed : Type} [Fintype Seed] {n : Nat} (f : Seed → Transcript n → Bool) (truth : Transcript n → Bool)
    (h : ∀ x, 3 * eventCount Seed (fun s => f s x ≠ truth x) ≤ Fintype.card Seed) :
    9 * eventCount (AmplifiedSeed Seed n) (fun t => ∃ x, majority (fun i => f (t i) x) ≠ truth x) ≤
      Fintype.card (AmplifiedSeed Seed n) := by
  classical
  let Ω := AmplifiedSeed Seed n
  let event (t : Ω) (x : Transcript n) := majority (fun i => f (t i) x) ≠ truth x
  let bad (x : Transcript n) := @Finset.filter Ω (fun t => event t x) (fun _ => Classical.propDecidable _) Finset.univ
  let union := @Finset.filter Ω (fun t => ∃ x, event t x) (fun _ => Classical.propDecidable _) Finset.univ
  have eq : union = (Finset.univ : Finset (Transcript n)).biUnion bad := by
    ext t
    simp only [union, bad, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  have local_bound (x : Transcript n) : (16 * 2 ^ n) * (bad x).card ≤ Fintype.card Ω :=
    small_point_error n (fun s => f s x) (truth x) (h x)
  have scaled : (16 * 2 ^ n) * union.card ≤ 2 ^ n * Fintype.card Ω := by
    rw [eq]
    calc
      _ ≤ (16 * 2 ^ n) * ∑ x : Transcript n, (bad x).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ x : Transcript n, (16 * 2 ^ n) * (bad x).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Transcript n, Fintype.card Ω := Finset.sum_le_sum fun x _ => local_bound x
      _ = _ := by simp
  rw [show (16 * 2 ^ n) * union.card = 2 ^ n * (16 * union.card) by ac_rfl] at scaled
  have cancel := Nat.le_of_mul_le_mul_left scaled (Nat.pow_pos (by decide))
  change 9 * union.card ≤ Fintype.card Ω
  omega

private theorem indicator_total {A : Type} [Fintype A] (P : A → Prop) :
    (∑ a : A, indicator (P a) (1 : Nat)) = eventCount A P := by
  classical
  unfold eventCount indicator
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem count_fibers {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop) :
    eventCount (A × B) (fun ab => P ab.1 ab.2) = ∑ a, eventCount B (P a) := by
  rw [← indicator_total, Fintype.sum_prod_type]
  simp only [indicator_total]

/-- Combine an approximate environment with two independent auxiliary
trials. Bad environment seeds can fail arbitrarily. Each good seed has
at most one third error per auxiliary trial, and OR is one-sided. -/
theorem double_trial_shared_seed {Seed Tape : Type} [Fintype Seed] [Fintype Tape] (bad : Seed → Prop)
    (trial : Seed → Tape → Bool) (truth : Bool)
    (hseed : 9 * eventCount Seed bad ≤ Fintype.card Seed)
    (hyes : truth = true → ∀ s, ¬bad s → 3 * eventCount Tape (fun t => trial s t = false) ≤ Fintype.card Tape)
    (hno : truth = false → ∀ s, ¬bad s → ∀ t, trial s t = false) :
    3 * eventCount (Seed × (Tape × Tape)) (fun t => (trial t.1 t.2.1 || trial t.1 t.2.2) ≠ truth) ≤
      Fintype.card (Seed × (Tape × Tape)) := by
  classical
  let N := Fintype.card Seed
  let K := Fintype.card Tape
  let B := Fintype.card (Tape × Tape)
  let fiber (s : Seed) := eventCount (Tape × Tape) (fun t => (trial s t.1 || trial s t.2) ≠ truth)
  have square (s : Seed) : eventCount (Tape × Tape) (fun t => trial s t.1 = false ∧ trial s t.2 = false) =
      (eventCount Tape (fun t => trial s t = false)) ^ 2 := by
    rw [count_fibers (fun a b => trial s a = false ∧ trial s b = false), sq]
    have each (a : Tape) : eventCount Tape (fun b => trial s a = false ∧ trial s b = false) =
      indicator (trial s a = false) 1 * eventCount Tape (fun b => trial s b = false) := by
      by_cases h : trial s a = false
      · simp only [h, true_and, indicator, ite_true, one_mul]
      · simp [h, indicator, eventCount]
    simp_rw [each]
    rw [← Finset.sum_mul, indicator_total]
  have mass (s : Seed) : 9 * fiber s ≤ B + if bad s then 9 * B else 0 := by
    by_cases hs : bad s
    · have sub := eventCount_mono (Q := fun _ : Tape × Tape => True)
        (P := fun t => (trial s t.1 || trial s t.2) ≠ truth) (fun _ _ => trivial)
      change fiber s ≤ eventCount (Tape × Tape) (fun _ => True) at sub
      have ht : eventCount (Tape × Tape) (fun _ => True) = B := by simp [eventCount, B]
      have bd : fiber s ≤ B := sub.trans_eq ht
      simp only [hs, ite_true]
      exact (Nat.mul_le_mul_left _ bd).trans (Nat.le_add_left _ _)
    · simp only [hs, ite_false, Nat.add_zero]
      cases ht : truth
      · simp only [fiber, ht, hno ht s hs, Bool.false_or, ne_eq, not_true_eq_false, eventCount, Finset.filter_false,
          Finset.card_empty, Nat.mul_zero, Nat.zero_le]
      · have hh := Nat.pow_le_pow_left (hyes ht s hs) 2
        rw [mul_pow] at hh
        simp only [fiber, ht, ne_eq, Bool.not_eq_true, Bool.or_eq_false_iff, square]
        rw [show B = K * K from Fintype.card_prod Tape Tape, ← sq]
        exact hh
  have total := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset Seed)) => mass s)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  have bad_weight : (∑ s, if bad s then 9 * B else 0) = (9 * eventCount Seed bad) * B := by
    calc
      _ = ∑ s, indicator (bad s) 1 * (9 * B) := Finset.sum_congr rfl fun s _ => by by_cases hs : bad s <;> simp [indicator, hs]
      _ = _ := by rw [← Finset.sum_mul, indicator_total]; ac_rfl
  rw [bad_weight] at total
  rw [count_fibers (A := Seed) (B := Tape × Tape) (fun s t => (trial s t.1 || trial s t.2) ≠ truth), Fintype.card_prod]
  change 3 * (∑ s, fiber s) ≤ N * B
  change 9 * (∑ s, fiber s) ≤ N * B + (9 * eventCount Seed bad) * B at total
  have hd := Nat.mul_le_mul_right B hseed
  change _ ≤ N * B at hd
  omega

end NPOracle.TodaExistential
