import Theoretical.Quantum.PhaseGram
import Theoretical.Quantum.TwistedPhaseGramModel

open scoped BigOperators

namespace NPOracle.PhaseGram

variable {a m : Nat}

private theorem previous_zero : previous a 0 = Fin.last a :=
  (Equiv.symm_apply_eq _).2 (finRotate_last (n := a)).symm

private theorem previous_succ (j : Fin a) : previous a j.succ = j.castSucc := by
  apply (Equiv.symm_apply_eq _).2
  symm
  have h := finRotate_of_lt j.isLt
  exact h

private theorem xor_indicator (p q : Bool) :
    (if Bool.xor p q then 1 else 0) = indicator (p ≠ q) 1 := by
  cases p <;> cases q <;> simp [indicator]

theorem twisted_changes_count (m : Nat) (w : Fin (a + 1) → Bool) :
    twistedChanges m w = wordChanges w +
      indicator (w (Fin.last a) ≠ Bool.xor (decide (m % 2 = 1)) (w 0)) 1 := by
  unfold twistedChanges
  rw [Fin.sum_univ_succ, wordChanges, total_eq_sum]
  simp only [twistedEdge, twistedShift, previous_zero, previous_succ, boundaryTwist,
    ite_true, Fin.succ_ne_zero, ite_false, Bool.xor_false]
  rw [Nat.add_comm, Bool.xor_assoc]
  simp only [xor_indicator]

theorem twisted_changes_shift (m : Nat) (w : Fin (a + 1) → Bool) :
    twistedChanges m (twistedShift m w) = twistedChanges m w := by
  have he (i : Fin (a + 1)) : twistedEdge m (twistedShift m w) i = twistedEdge m w (previous a i) := by
    simp only [twistedEdge, twistedShift]
    cases w (previous a (previous a i)) <;> cases w (previous a i) <;>
      cases boundaryTwist m (previous a i) <;> cases boundaryTwist m i <;> rfl
  simp only [twistedChanges, he]
  exact Equiv.sum_comp (previous a) (fun i => if twistedEdge m w i then 1 else 0)

theorem word_changes_twisted_shift_le (w : Fin (a + 1) → Bool) (h : wordChanges w ≤ m) :
    wordChanges (twistedShift m w) ≤ m := by
  have hc : twistedChanges m w ≤ m := by
    rw [twisted_changes_count]
    by_cases he : wordChanges w = m
    · have hp := word_changes_parity w
      rw [he] at hp ⊢
      rw [hp]
      cases w 0 <;> cases w (Fin.last a) <;> simp [indicator]
    · have hlt := lt_of_le_of_ne h he
      unfold indicator
      split <;> omega
  rw [← twisted_changes_shift, twisted_changes_count] at hc
  omega

theorem sign_xor (x y : Bool) : sign (Bool.xor x y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

private theorem word_product_change_sign (x : Bool) (w : Fin (a + 1) → Bool) (i j : Fin (a + 1)) :
    wordProduct (fun k => Bool.xor x (w k)) i j = wordProduct w i j := by
  cases x <;> cases hi : w i <;> cases hj : w j <;> simp [wordProduct, sign, hi, hj]

theorem twisted_shift_word_product (m : Nat) (w : Fin (a + 1) → Bool) (i j : Fin (a + 1)) :
    wordProduct (twistedShift m w) i j =
      sign (boundaryTwist m i) * sign (boundaryTwist m j) * wordProduct w (previous a i) (previous a j) := by
  simp only [twistedShift, wordProduct, sign_xor]
  ring

private theorem normalized_legal_gram (w : Fin (a + 1) → Bool) (h : wordChanges w ≤ m) :
    ∃ v : LegalWord a m, ∀ i j, wordProduct w i j = wordProduct v.val i j := by
  obtain ⟨cuts, hcuts, hword⟩ := word_up_to_sign_of_changes_le w h
  obtain ⟨v, hv⟩ := subset_word_realized cuts hcuts
  refine ⟨v, fun i j => ?_⟩
  rw [show w = fun k => Bool.xor (w 0) (v.val k) from by rw [hv]; exact funext hword]
  exact word_product_change_sign _ _ _ _

private theorem pure_of_word_mixture {T : Type} [Fintype T] (words : T → Fin (a + 1) → Bool)
    (hword : ∀ t, wordChanges (words t) ≤ m) (p : T → ℝ)
    (hpos : ∀ t, 0 ≤ p t) (hmass : ∑ t, p t = 1) :
    PureBatchGram m (fun i j => ↑(∑ t, p t * wordProduct (words t) i j)) := by
  classical
  let code (t : T) := Classical.choose (normalized_legal_gram (words t) (hword t))
  have hcode (t : T) (i j : Fin (a + 1)) :
      wordProduct (words t) i j = wordProduct (code t).val i j :=
    Classical.choose_spec (normalized_legal_gram (words t) (hword t)) i j
  let q (w : LegalWord a m) := ∑ t ∈ Finset.univ.filter (fun t => code t = w), p t
  apply (pure_batch_gram_iff _).mpr
  refine ⟨q, (fun w => Finset.sum_nonneg fun _ _ => hpos _), ?_, ?_⟩
  · exact (Finset.sum_fiberwise Finset.univ code p).trans hmass
  · funext i j
    unfold convexGram
    congr 1
    symm
    calc
      _ = ∑ w : LegalWord a m, ∑ t ∈ Finset.univ.filter (fun t => code t = w),
          p t * wordProduct w.val i j := by simp only [q, Finset.sum_mul]
      _ = ∑ w : LegalWord a m, ∑ t ∈ Finset.univ.filter (fun t => code t = w),
          p t * wordProduct (words t) i j := by
        apply Finset.sum_congr rfl
        intro w _
        apply Finset.sum_congr rfl
        intro t ht
        rw [hcode t i j, (Finset.mem_filter.mp ht).2]
      _ = _ := Finset.sum_fiberwise _ code _

/-- Twisted shift preserves feasibility of the single-batch Gram. -/
theorem twisted_gram_feasible {G : Fin (a + 1) → Fin (a + 1) → ℂ} (h : PureBatchGram m G) :
    PureBatchGram m (twistedConjugate m G) := by
  obtain ⟨p, hp, hmass, rfl⟩ := (pure_batch_gram_iff _).mp h
  let words (w : LegalWord a m) := twistedShift m w.val
  have hword (w : LegalWord a m) : wordChanges (words w) ≤ m := by
    apply word_changes_twisted_shift_le
    obtain ⟨code, hlen, hw⟩ := w.property
    rw [← hw]
    exact (batch_phase_changes_le code).trans hlen
  have he : twistedConjugate m (convexGram p) = fun i j => ↑(∑ w, p w * wordProduct (words w) i j) := by
    funext i j
    simp only [twistedConjugate, convexGram, ← Complex.ofReal_mul, Finset.mul_sum, words,
      twisted_shift_word_product]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [he]
  exact pure_of_word_mixture words hword p hp hmass

/-- Feasible one-batch Grams can be mixed with arbitrary finite probabilities. -/
theorem pure_batch_gram_mixture {T : Type} [Fintype T]
    (G : T → Fin (a + 1) → Fin (a + 1) → ℂ) (h : ∀ t, PureBatchGram m (G t)) (p : T → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hmass : ∑ t, p t = 1) :
    PureBatchGram m (fun i j => ∑ t, (p t : ℂ) * G t i j) := by
  classical
  choose q hq hqm hG using fun t => (pure_batch_gram_iff (m := m) (G t)).mp (h t)
  let words (tw : T × LegalWord a m) := tw.2.val
  let weight (tw : T × LegalWord a m) := p tw.1 * q tw.1 tw.2
  have hw (tw : T × LegalWord a m) : wordChanges (words tw) ≤ m := by
    obtain ⟨code, hlen, hw⟩ := tw.2.property
    change wordChanges tw.2.val ≤ m
    rw [← hw]
    exact (batch_phase_changes_le code).trans hlen
  have ht : (∑ tw, weight tw) = 1 := by
    simp only [weight, Fintype.sum_prod_type, ← Finset.mul_sum, hqm, mul_one, hmass]
  have hr : (fun i j => ∑ t, (p t : ℂ) * G t i j) =
      fun i j => (↑(∑ tw, weight tw * wordProduct (words tw) i j) : ℂ) := by
    funext i j
    simp only [hG, convexGram, Fintype.sum_prod_type, weight, words, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Finset.mul_sum, mul_assoc]
  rw [hr]
  exact pure_of_word_mixture words hw weight (fun tw => mul_nonneg (hp _) (hq _ _)) ht

private def prefixTwist (m k : Nat) (i : Fin (a + 1)) : Bool :=
  if i.val < k then decide (m % 2 = 1) else false

private theorem prefix_twist_step (m k : Nat) (hk : k ≤ a) (i : Fin (a + 1)) :
    Bool.xor (prefixTwist m k (previous a i)) (boundaryTwist m i) = prefixTwist m (k + 1) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [previous_zero]
    simp [prefixTwist, boundaryTwist, Nat.not_lt.mpr hk]
  · rw [previous_succ]
    have hlt : j.val + 1 < k + 1 ↔ j.val < k := by omega
    simp [prefixTwist, boundaryTwist, hlt]

open Fin.NatCast in
private theorem previous_iterate (k : Nat) (i : Fin (a + 1)) :
    (previous a)^[k] i = i - (Nat.cast k : Fin (a + 1)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [previous, finRotate_symm_apply, Nat.cast_succ, sub_sub, add_comm]

private theorem twisted_conjugate_iterate_apply (G : Fin (a + 1) → Fin (a + 1) → ℂ)
    (k : Nat) (hk : k ≤ a + 1) (i j : Fin (a + 1)) :
    (twistedConjugate m)^[k] G i j =
      (↑(sign (prefixTwist m k i) * sign (prefixTwist m k j)) : ℂ) *
        G ((previous a)^[k] i) ((previous a)^[k] j) := by
  induction k generalizing i j with
  | zero => simp [prefixTwist, sign]
  | succ k ih =>
    rw [Function.iterate_succ_apply', twistedConjugate, ih (by omega) (previous a i) (previous a j),
      Function.iterate_succ_apply (previous a),
      Function.iterate_succ_apply (previous a), ← prefix_twist_step m k (by omega) i,
      ← prefix_twist_step m k (by omega) j]
    simp only [sign_xor, Complex.ofReal_mul]
    ring

open Fin.NatCast in
theorem twisted_gram_period (m : Nat) (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    (twistedConjugate m)^[a + 1] G = G := by
  funext i j
  rw [twisted_conjugate_iterate_apply _ _ le_rfl, previous_iterate, previous_iterate]
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.natCast_self, sub_zero, prefixTwist, hi, hj, ite_true]
  by_cases h : m % 2 = 1 <;> simp [h, sign]

theorem twisted_average_invariant (m : Nat) (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    twistedConjugate m (twistedAverage m G) = twistedAverage m G := by
  funext i j
  let C (k : Nat) := (twistedConjugate m)^[k] G
  let c : ℂ := (↑((a + 1 : ℕ)) : ℂ)⁻¹
  let s : ℂ := ↑(sign (boundaryTwist m i) * sign (boundaryTwist m j))
  change s * (c * ∑ k : Fin (a + 1), C k.val (previous a i) (previous a j)) =
    c * ∑ k : Fin (a + 1), C k.val i j
  rw [← mul_assoc, mul_comm s c, mul_assoc, Finset.mul_sum]
  have hs (k : Fin (a + 1)) : s * C k.val (previous a i) (previous a j) = C (k.val + 1) i j := by
    simp only [C, Function.iterate_succ_apply', s]
    rfl
  simp only [hs]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => C (k + 1) i j),
    Fin.sum_univ_eq_sum_range (fun k => C k i j),
    Finset.sum_range_succ (fun k => C (k + 1) i j), Finset.sum_range_succ' (fun k => C k i j)]
  have hperiod : C (a + 1) = C 0 := twisted_gram_period m G
  rw [hperiod]

theorem twisted_average_feasible {G : Fin (a + 1) → Fin (a + 1) → ℂ} (h : PureBatchGram m G) :
    PureBatchGram m (twistedAverage m G) := by
  let C (k : Nat) := (twistedConjugate m)^[k] G
  have hC (k : Nat) : PureBatchGram m (C k) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      change PureBatchGram m ((twistedConjugate m)^[k + 1] G)
      rw [Function.iterate_succ_apply']
      exact twisted_gram_feasible ih
  let c : ℝ := (↑((a + 1 : ℕ)) : ℝ)⁻¹
  have hc : (∑ _ : Fin (a + 1), c) = 1 := by
    have hn : (↑a + 1 : ℝ) ≠ 0 := by positivity
    simp [c, hn]
  have hmix := pure_batch_gram_mixture (fun k : Fin (a + 1) => C k.val) (fun k => hC k)
    (fun (_ : Fin (a + 1)) => c) (fun _ => by dsimp [c]; positivity) hc
  have he : (fun i j => ∑ k : Fin (a + 1), (c : ℂ) * C k.val i j) = twistedAverage m G := by
    funext i j
    rw [← Finset.mul_sum]
    simp [c, C, twistedAverage]
  rwa [he] at hmix

end NPOracle.PhaseGram
