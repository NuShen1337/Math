import Theoretical.Hierarchy.Advice.OracleAmplificationModel
import Theoretical.Hierarchy.Advice.AmplificationCutoff
import Theoretical.Hierarchy.Advice.Lautemann
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators Topology
open Filter

namespace NPOracle

private theorem indicator_total {A : Type} [Fintype A] (P : A → Prop) :
    ∑ x, indicator (P x) 1 = eventCount A P := by
  classical
  simp [indicator, eventCount]

private theorem repetition_moment {Ω : Type} [Fintype Ω] (bad : Ω → Prop) (n : Nat) :
    (∑ tapes : Fin n → Ω, (2 : Nat) ^ repetitionErrors bad tapes) =
      (Fintype.card Ω + eventCount Ω bad) ^ n := by
  classical
  have oneTape (x : Ω) : (2 : Nat) ^ indicator (bad x) 1 = 1 + indicator (bad x) 1 := by
    by_cases hx : bad x <;> simp [indicator, hx]
  have hsum : (∑ x : Ω, (2 : Nat) ^ indicator (bad x) 1) = Fintype.card Ω + eventCount Ω bad := by
    simp only [oneTape, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      indicator_total]
  calc
    _ = (∑ x : Ω, (2 : Nat) ^ indicator (bad x) 1) ^ n := by
      rw [Fintype.sum_pow]
      apply Finset.sum_congr rfl
      intro tapes _
      exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun i => indicator (bad (tapes i)) 1) 2).symm
    _ = _ := by rw [hsum]

/-- With at most one-third error per independent uniform tape, the event
that at least half of 2k repetitions fail has probability at most (8/9)^k. -/
theorem independent_majority_failure {Ω : Type} [Fintype Ω] (bad : Ω → Prop)
    (k : Nat) (h : 3 * eventCount Ω bad ≤ Fintype.card Ω) :
    (eventCount (Fin (2 * k) → Ω) (fun tapes => k ≤ repetitionErrors bad tapes) : ℝ) ≤
      (8 / 9 : ℝ) ^ k * (Fintype.card Ω : ℝ) ^ (2 * k) := by
  classical
  let P (tapes : Fin (2 * k) → Ω) := k ≤ repetitionErrors bad tapes
  have hsum : (2 : Nat) ^ k * eventCount (Fin (2 * k) → Ω) P ≤
      (Fintype.card Ω + eventCount Ω bad) ^ (2 * k) := by
    rw [← repetition_moment, ← indicator_total, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro tapes _
    by_cases ht : P tapes
    · simpa only [indicator, ite_eq_left ht, mul_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    · simp [indicator, ht]
  have hcard : (Fintype.card Ω : ℝ) + eventCount Ω bad ≤ (4 / 3) * (Fintype.card Ω : ℝ) := by
    have h' : (3 : ℝ) * eventCount Ω bad ≤ Fintype.card Ω := by exact_mod_cast h
    linarith only [h']
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  apply (mul_le_mul_iff_right₀ hpow).mp
  calc
    _ ≤ ((Fintype.card Ω : ℝ) + eventCount Ω bad) ^ (2 * k) := by exact_mod_cast hsum
    _ ≤ ((4 / 3 : ℝ) * Fintype.card Ω) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) hcard _
    _ = _ := by
      rw [mul_pow, pow_mul (4 / 3 : ℝ) 2 k, show (4 / 3 : ℝ) ^ 2 = 2 * (8 / 9) by norm_num,
        mul_pow, mul_assoc]

private theorem majority_tape_error {G : Type} [Fintype G] (f : G → Bool) (k : Nat) (answer : Bool)
    (herror : 3 * eventCount G (fun t => f t ≠ answer) ≤ Fintype.card G) :
    let A := majorityAccept f k
    let size := Fintype.card (Fin (2 * k) → G)
    (if answer then (size - A.card : Nat) else A.card : ℝ) ≤ (8 / 9 : ℝ) ^ k * size := by
  classical
  let H := Fin (2 * k) → G
  let A := majorityAccept f k
  have count_eq : Fintype.card H = Fintype.card G ^ (2 * k) := by
    simp [H]
  let bad (t : G) := f t ≠ answer
  have bound := independent_majority_failure bad k herror
  rw [← Nat.cast_pow, ← count_eq] at bound
  have hcomp : eventCount H (fun tapes => tapes ∉ A) = Fintype.card H - A.card := by
    calc
      _ = ((Finset.univ : Finset H) \ A).card := by
        unfold eventCount
        congr 1
        ext tapes
        simp
      _ = _ := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  cases answer with
  | false =>
    change (A.card : ℝ) ≤ _
    have hcard : A.card = eventCount H (fun tapes =>
        k < repetitionErrors (fun t => f t = true) tapes) := by
      unfold A majorityAccept eventCount
      congr 1
      ext tapes
      simp
    rw [hcard]
    refine (Nat.cast_le.mpr (eventCount_mono ?_)).trans bound
    intro tapes ht
    have hbad : bad = fun t => f t = true := funext fun t => propext (by simp [bad])
    rw [hbad]
    exact ht.le
  | true =>
    change ((Fintype.card H - A.card : Nat) : ℝ) ≤ _
    rw [← hcomp]
    refine (Nat.cast_le.mpr (eventCount_mono ?_)).trans bound
    intro tapes ht
    have half : repetitionErrors (fun t => f t = true) tapes ≤ k := by
      simpa [A, majorityAccept] using ht
    have total : repetitionErrors (fun t => f t = true) tapes + repetitionErrors bad tapes = 2 * k := by
      unfold repetitionErrors
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _ : Fin (2 * k), (1 : Nat) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : f (tapes i) = true <;> simp [indicator, h, bad]
        _ = _ := by simp
    omega

/-- A linear number of repetitions in the original tape length suffices
for the Lautemann cover to distinguish either answer exactly. -/
theorem majority_shift_cover_at {G : Type} [Group G] [Fintype G] (d k : Nat)
    (hsize : Fintype.card G ≤ 2 ^ d) (repetitions : 100 ≤ k) (width : d ≤ k)
    (f : G → Bool) (answer : Bool)
    (herr : 3 * eventCount G (fun t => f t ≠ answer) ≤ Fintype.card G) :
    CoversByShifts (majorityAccept f k) (2 * k * d + 1) ↔ answer = true := by
  let t := 2 * k * d + 1
  let H := Fin (2 * k) → G
  let A := majorityAccept f k
  let p : ℝ := (8 / 9) ^ k
  have hk : 0 < k := by omega
  have htp : 0 < t := by dsimp [t]; omega
  have hp : 0 ≤ p := by positivity
  have small : (k : ℝ) ^ 2 * p < 1 / 3 := amplify_explicit_cutoff k repetitions
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdR : (d : ℝ) ≤ k := by exact_mod_cast width
  have hpThird : p < 1 / 3 := by
    have h : p ≤ (k : ℝ) ^ 2 * p := by
      exact (one_mul p).symm.le.trans (mul_le_mul_of_nonneg_right (one_le_pow₀ hkR) hp)
    exact h.trans_lt small
  have htBound : (t : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by
    have hkd := mul_le_mul_of_nonneg_left hdR (show 0 ≤ (k : ℝ) by positivity)
    have hks : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
    dsimp [t]
    push_cast
    linarith only [hkd, hks]
  have htSmall : (t : ℝ) * p < 1 := by
    have hb := mul_le_mul_of_nonneg_right htBound hp
    linarith only [hb, small]
  let _ : Nonempty H := ⟨fun _ => 1⟩
  have hc : 0 < (Fintype.card H : ℝ) := by exact_mod_cast (Fintype.card_pos (α := H))
  have hcount : Fintype.card H ≤ 2 ^ t := by
    simp only [H, Fintype.card_fun, Fintype.card_fin]
    refine (Nat.pow_le_pow_left hsize _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    dsimp [t]
    rw [Nat.mul_comm d]
    omega
  change CoversByShifts A t ↔ answer = true
  have errors := majority_tape_error f k answer herr
  cases answer with
  | false =>
    have hA : (A.card : ℝ) ≤ p * Fintype.card H := errors
    have hn : (t : ℝ) * A.card < Fintype.card H := by
      calc
        _ ≤ (t : ℝ) * (p * Fintype.card H) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ < (Fintype.card H : ℝ) := by
          rw [← mul_assoc]
          exact (mul_lt_mul_of_pos_right htSmall hc).trans_eq (one_mul _)
    have hnNat : t * A.card < Fintype.card H := by exact_mod_cast hn
    simpa using small_acceptance_has_no_cover A t hnNat
  | true =>
    let m := Fintype.card H
    let lost := m - A.card
    have hlost : (lost : ℝ) ≤ p * m := errors
    have hthird : (lost : ℝ) ≤ (m : ℝ) / 3 := by
      have hi := mul_le_mul_of_nonneg_right hpThird.le hc.le
      linarith only [hlost, hi]
    have hpow : (m : ℝ) * (lost : ℝ) ^ t < (m : ℝ) ^ t := by
      have htpos : (t : Nat) ≠ 0 := htp.ne'
      calc
        _ ≤ (2 : ℝ) ^ t * ((m : ℝ) / 3) ^ t :=
          mul_le_mul (by exact_mod_cast hcount) (pow_le_pow_left₀ (by positivity) hthird _) (by positivity) (by positivity)
        _ = (2 / 3 : ℝ) ^ t * (m : ℝ) ^ t := by rw [← mul_pow, ← mul_pow]; congr 1; ring
        _ < _ := by
          have hfactor : (2 / 3 : ℝ) ^ t < 1 := pow_lt_one₀ (by norm_num) (by norm_num) htpos
          exact (mul_lt_mul_of_pos_right hfactor (pow_pos hc _)).trans_eq (one_mul _)
    have hpowNat : m * lost ^ t < m ^ t := by exact_mod_cast hpow
    exact ⟨fun _ => rfl, fun _ => loud_acceptance_has_cover A t hpowNat⟩

theorem majority_shift_cover {G : Type} [Group G] [Fintype G] (d : Nat)
    (hsize : Fintype.card G ≤ 2 ^ d) :
    ∃ k₀ : Nat, ∀ (f : G → Bool) (answer : Bool),
      3 * eventCount G (fun t => f t ≠ answer) ≤ Fintype.card G →
      let k := max k₀ (d + 1)
      CoversByShifts (majorityAccept f k) (2 * k * d + 1) ↔ answer = true := by
  refine ⟨100, fun f answer error => ?_⟩
  exact majority_shift_cover_at d (max 100 (d + 1)) hsize (Nat.le_max_left _ _)
    ((Nat.le_succ d).trans (Nat.le_max_right _ _)) f answer error

end NPOracle
