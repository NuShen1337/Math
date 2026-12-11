import Theoretical.Quantum.PhaseGramModel
import Theoretical.Quantum.OrderedPhase

open scoped BigOperators

namespace NPOracle

namespace PhaseGram

variable {a m : Nat}

private def properCut (t : Fin a) : ThresholdPhase a :=
  (t.succ.castSucc, true)

private theorem subset_internal {cuts : Finset (Fin a)} :
    ∃ code : List (ThresholdPhase a), code.length = cuts.card ∧ batchPhaseWord code = subsetWord cuts := by
  classical
  induction cuts using Finset.induction_on with
  | empty => exact ⟨[], rfl, funext fun i => by simp [batchPhaseWord, subsetWord]⟩
  | @insert t cuts ht ih =>
    obtain ⟨code, hlen, hcode⟩ := ih
    refine ⟨properCut t :: code, by simp [hlen, Finset.card_insert_of_notMem ht], ?_⟩
    funext i
    change Bool.xor (decide (t.val + 1 ≤ i.val)) (batchPhaseWord code i) = subsetWord (insert t cuts) i
    rw [hcode]
    unfold subsetWord
    rw [Finset.filter_insert]
    by_cases hi : t.val + 1 ≤ i.val
    · simp only [hi, ite_true, decide_true, Bool.true_xor]
      rw [Finset.card_insert_of_notMem (fun h => ht (Finset.mem_filter.mp h).1)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    · simp [hi]

private theorem subset_delta {cuts : Finset (Fin a)} (t : Fin a) :
    Bool.xor (subsetWord cuts t.castSucc) (subsetWord cuts t.succ) = decide (t ∈ cuts) := by
  classical
  let f := cuts.filter fun u => u.val + 1 ≤ t.val
  have h : cuts.filter (fun u => u.val + 1 ≤ t.val + 1) = if t ∈ cuts then insert t f else f := by
    ext u
    by_cases hu : u ∈ cuts <;> by_cases ht : t ∈ cuts <;> simp only [hu, ht, ite_true, ite_false,
      Finset.mem_insert, Finset.mem_filter, f, true_and, false_and]
    · constructor
      · intro he
        by_cases heq : u = t
        · exact Or.inl heq
        · have hne : u.val ≠ t.val := fun hh => heq (Fin.ext hh)
          exact Or.inr (by omega)
      · rintro (rfl | hh) <;> omega
    · constructor
      · intro he
        have hne : u.val ≠ t.val := fun hh => ht (Fin.ext hh ▸ hu)
        omega
      · omega
    · simp [show u ≠ t from fun h => hu (h ▸ ht)]
  change Bool.xor (decide (f.card % 2 = 1))
    (decide ((cuts.filter fun u => u.val + 1 ≤ t.val + 1).card % 2 = 1)) = _
  rw [h]
  by_cases ht : t ∈ cuts
  · rw [ite_eq_left ht, Finset.card_insert_of_notMem (show t ∉ f by simp [f]), decide_eq_true ht]
    have he : (decide ((f.card + 1) % 2 = 1) : Bool) = !(decide (f.card % 2 = 1)) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [he]
    cases (decide (f.card % 2 = 1)) <;> rfl
  · simp [ht]

theorem word_up_to_sign_of_changes_le (w : Fin (a + 1) → Bool) (h : wordChanges w ≤ m) :
    ∃ cuts : Finset (Fin a), cuts.card ≤ m ∧
      ∀ i, w i = Bool.xor (w 0) (subsetWord cuts i) := by
  classical
  let cuts : Finset (Fin a) := Finset.univ.filter fun t => w t.castSucc ≠ w t.succ
  have he : cuts.card = wordChanges w := by
    rw [wordChanges, total_eq_sum, Finset.card_eq_sum_ones]
    unfold cuts
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : w t.castSucc ≠ w t.succ <;> simp [ht, indicator]
  refine ⟨cuts, he ▸ h, fun i => ?_⟩
  ·
    induction i using Fin.induction with
    | zero => simp [subsetWord]
    | succ t ih =>
      have hd := subset_delta (cuts := cuts) t
      have hc : (decide (t ∈ cuts) : Bool) = Bool.xor (w t.castSucc) (w t.succ) := by
        have hm : t ∈ cuts ↔ w t.castSucc ≠ w t.succ := by simp [cuts]
        cases hp : w t.castSucc <;> cases hq : w t.succ <;> simp_all
      rw [hc, ih] at hd
      generalize w 0 = b at hd ⊢
      generalize subsetWord cuts t.castSucc = c at hd
      generalize subsetWord cuts t.succ = d at hd ⊢
      generalize w t.succ = e at hd ⊢
      cases b <;> cases c <;> cases d <;> cases e <;> simp_all

theorem legal_word_up_to_sign (w : LegalWord a m) :
    ∃ cuts : Finset (Fin a), cuts.card ≤ m ∧
      ∀ i, w.val i = Bool.xor (w.val 0) (subsetWord cuts i) := by
  obtain ⟨code, hcode, hw⟩ := w.property
  apply word_up_to_sign_of_changes_le
  rw [← hw]
  exact (batch_phase_changes_le code).trans hcode

theorem subset_word_realized (cuts : Finset (Fin a)) (h : cuts.card ≤ m) :
    ∃ w : LegalWord a m, w.val = subsetWord cuts := by
  obtain ⟨code, hlen, hcode⟩ := subset_internal (cuts := cuts)
  exact ⟨⟨subsetWord cuts, code, hlen ▸ h, hcode⟩, rfl⟩

private theorem phase_inner {B : Type} [Fintype B] (word : B → Fin (a + 1) → Bool)
    (ψ : EuclideanSpace ℂ B) (i j : Fin (a + 1)) :
    inner ℂ (phaseState (fun b => word b i) ψ) (phaseState (fun b => word b j) ψ) =
      ↑(∑ b, ‖ψ b‖ ^ 2 * wordProduct (word b) i j) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [RCLike.inner_apply]
  change (if word b j then -(ψ b) else ψ b) *
    (starRingEnd ℂ) (if word b i then -(ψ b) else ψ b) = _
  cases hi : word b i <;> cases hj : word b j <;>
    simp [hi, hj, wordProduct, sign, Complex.mul_conj, Complex.sq_norm]

/-- The Gram matrices obtainable from pure states in one diagonal phase batch
are exactly the convex combinations of the legal sign-word Grams. -/
theorem pure_batch_gram_iff (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    PureBatchGram m G ↔
    ∃ weight : LegalWord a m → ℝ,
      (∀ w, 0 ≤ weight w) ∧ (∑ w, weight w) = 1 ∧ G = convexGram weight := by
  classical
  constructor
  · rintro ⟨B, finite, cuts, ψ, hcuts, hψ, hG⟩
    let _ : Fintype B := finite
    let word (b : B) : LegalWord a m := ⟨batchPhaseWord (cuts b), cuts b, hcuts b, rfl⟩
    let weight (w : LegalWord a m) : ℝ :=
      ∑ b ∈ Finset.univ.filter (fun b => word b = w), ‖ψ b‖ ^ 2
    refine ⟨weight, fun w => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_, ?_⟩
    · calc
        _ = ∑ b, ‖ψ b‖ ^ 2 := Finset.sum_fiberwise Finset.univ word (fun b => ‖ψ b‖ ^ 2)
        _ = _ := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    · funext i j
      rw [← hG i j, phase_inner, convexGram]
      congr 1
      symm
      calc
        _ = ∑ w : LegalWord a m, ∑ b ∈ Finset.univ.filter (fun b => word b = w),
            ‖ψ b‖ ^ 2 * wordProduct w.val i j := by simp only [weight, Finset.sum_mul]
        _ = ∑ w : LegalWord a m, ∑ b ∈ Finset.univ.filter (fun b => word b = w),
            ‖ψ b‖ ^ 2 * wordProduct (word b).val i j := by
          apply Finset.sum_congr rfl
          intro w _
          apply Finset.sum_congr rfl
          intro b hb
          rw [(Finset.mem_filter.mp hb).2]
        _ = _ := Finset.sum_fiberwise _ word _
  · rintro ⟨weight, hpos, htotal, rfl⟩
    let cuts (w : LegalWord a m) := Classical.choose w.property
    let ψ : EuclideanSpace ℂ (LegalWord a m) := WithLp.toLp 2 fun w => ↑(Real.sqrt (weight w))
    have hmass (w : LegalWord a m) : ‖ψ w‖ ^ 2 = weight w := by
      change ‖((Real.sqrt (weight w)) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hpos w)]
    have hu : ‖ψ‖ = 1 := by
      have hs : ‖ψ‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simpa only [hmass] using htotal
      nlinarith [norm_nonneg ψ]
    refine ⟨LegalWord a m, _, cuts, ψ, fun w => (Classical.choose_spec w.property).1, hu, ?_⟩
    intro i j
    rw [phase_inner, convexGram]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    rw [hmass, (Classical.choose_spec w.property).2]

end PhaseGram

end NPOracle
