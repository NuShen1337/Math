import Theoretical.WeakList.WeakListGauss
import Theoretical.Witness.ProbabilityModel
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity

open scoped BigOperators Polynomial

namespace NPOracle.WeakList

open Polynomial

section PolyVec

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem vecToPoly_coeff {M : Nat} (p : Fin M → F) (k : Nat) :
    (vecToPoly p).coeff k = if hk : k < M then p ⟨k, hk⟩ else 0 := by
  unfold vecToPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < M
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne; exact ite_eq_right (fun e => hne (Fin.ext e.symm))
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right (fun e => hk ?_)
    exact e ▸ i.isLt

theorem vecToPoly_natDegree_lt {M : Nat} (p : Fin M → F) (hM : 0 < M) :
    (vecToPoly p).natDegree < M := by
  by_cases hz : vecToPoly p = 0
  · simp [hz, hM]
  · exact (natDegree_lt_iff_degree_lt hz).mpr ((degree_lt_iff_coeff_zero _ _).mpr fun k hk => by
      rw [vecToPoly_coeff, dite_eq_right (Nat.not_lt.mpr hk)])

theorem vecToPoly_zero {M : Nat} : vecToPoly (polyZero (RingOps.ofField F) M) = 0 := by
  ext k; simp [vecToPoly_coeff, polyZero, RingOps.ofField]

theorem vecToPoly_one {M : Nat} (hM : 0 < M) :
    vecToPoly (polyOne (RingOps.ofField F) M) = 1 := by
  ext k; rw [vecToPoly_coeff, coeff_one]
  by_cases hk : k = 0
  · subst hk; simp [hM, polyOne, RingOps.ofField]
  · simp [hk, polyOne, RingOps.ofField]

theorem vecToPoly_X {M : Nat} (hM : 1 < M) :
    vecToPoly (polyX (RingOps.ofField F) M) = X := by
  ext k; rw [vecToPoly_coeff, coeff_X]
  by_cases hk : 1 = k
  · subst hk; simp [hM, polyX, RingOps.ofField]
  · simp [hk, Ne.symm hk, polyX, RingOps.ofField]

theorem vecToPoly_add {M : Nat} (p q : Fin M → F) :
    vecToPoly (polyAdd (RingOps.ofField F) p q) = vecToPoly p + vecToPoly q := by
  ext k; rw [coeff_add, vecToPoly_coeff, vecToPoly_coeff, vecToPoly_coeff]
  by_cases hk : k < M <;> simp [hk, polyAdd, RingOps.ofField]

theorem vecToPoly_scale {M : Nat} (c : F) (p : Fin M → F) :
    vecToPoly (polyScale (RingOps.ofField F) c p) = C c * vecToPoly p := by
  ext k; rw [coeff_C_mul, vecToPoly_coeff, vecToPoly_coeff]
  by_cases hk : k < M <;> simp [hk, polyScale, RingOps.ofField]

theorem polyEval_ofField {M : Nat} (p : Fin M → F) (x : F) :
    polyEval (RingOps.ofField F) p x = (vecToPoly p).eval x := by
  induction M with
  | zero =>
    unfold polyEval vecToPoly RingOps.ofField
    simp
  | succ M ih =>
    unfold polyEval RingOps.ofField
    rw [List.ofFn_succ, List.foldr_cons]
    change p 0 + x * polyEval (RingOps.ofField F) (fun i : Fin M => p i.succ) x = _
    rw [ih]
    unfold vecToPoly
    rw [Fin.sum_univ_succ, eval_add, eval_mul, eval_C, eval_pow, eval_X, Fin.val_zero, pow_zero, mul_one,
      eval_finsetSum, eval_finsetSum, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp only [Fin.val_succ, eval_mul, eval_C, eval_pow, eval_X, pow_succ']
    ring

theorem vecToPoly_mul {M : Nat} (p q : Fin M → F) :
    vecToPoly (polyMul (RingOps.ofField F) p q) = vecToPoly p * vecToPoly q := by
  ext k; rw [vecToPoly_coeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hk : k < 2 * M
  · rw [dite_eq_left hk]
    change vecSum (RingOps.ofField F) _ = _
    rw [vecSum_ofField]
    have h1 : (∑ i : Fin M,
        (if hi : i.val ≤ k ∧ k - i.val < M then (RingOps.ofField F).mul (p i) (q ⟨k - i.val, hi.2⟩)
         else (RingOps.ofField F).zero)) =
        ∑ i ∈ Finset.range (k + 1 + M),
          if i ≤ k then (vecToPoly p).coeff i * (vecToPoly q).coeff (k - i) else 0 := by
      have hl : (∑ i : Fin M,
          (if hi : i.val ≤ k ∧ k - i.val < M then p i * q ⟨k - i.val, hi.2⟩ else (0 : F))) =
          ∑ i ∈ Finset.range M,
            if i ≤ k then (vecToPoly p).coeff i * (vecToPoly q).coeff (k - i) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [vecToPoly_coeff p i.val, dite_eq_left i.isLt, vecToPoly_coeff q (k - i.val)]
        by_cases h1 : i.val ≤ k <;> by_cases h2 : k - i.val < M <;> simp [h1, h2]
      refine hl.trans (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_)
      rw [Finset.mem_range] at hi
      rw [vecToPoly_coeff p i, dite_eq_right hi, zero_mul, ite_self]
    have h2 : (∑ i ∈ Finset.range (k + 1), (vecToPoly p).coeff i * (vecToPoly q).coeff (k - i)) =
        ∑ i ∈ Finset.range (k + 1 + M),
          if i ≤ k then (vecToPoly p).coeff i * (vecToPoly q).coeff (k - i) else 0 := by
      refine (Finset.sum_congr rfl fun i hi => ?_).trans
        (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_)
      · rw [Finset.mem_range] at hi; exact (ite_eq_left (by omega)).symm
      · rw [Finset.mem_range] at hi; exact ite_eq_right (by omega)
    exact h1.trans h2.symm
  · rw [dite_eq_right hk]
    symm; apply Finset.sum_eq_zero; intro i _
    rw [vecToPoly_coeff, vecToPoly_coeff]
    by_cases h1 : i < M
    · rw [dite_eq_right (show ¬ k - i < M by omega), mul_zero]
    · rw [dite_eq_right h1, zero_mul]

theorem polyLen_le {M : Nat} (p : Fin M → F) : polyLen (RingOps.ofField F) p ≤ M :=
  Nat.sub_le _ _

theorem polyLen_eq_zero_iff {M : Nat} (p : Fin M → F) :
    polyLen (RingOps.ofField F) p = 0 ↔ vecToPoly p = 0 := by
  unfold polyLen
  set idx := findFirst fun i : Fin M => !((RingOps.ofField F).eq (p ⟨M - 1 - i.val, by omega⟩) (RingOps.ofField F).zero)
  have hle : idx ≤ M := findFirst_le _
  constructor
  · intro h
    have hge : idx = M := by omega
    ext k; rw [vecToPoly_coeff, coeff_zero]
    by_cases hk : k < M
    · rw [dite_eq_left hk]
      have hb := findFirst_before (fun i : Fin M => !((RingOps.ofField F).eq (p ⟨M - 1 - i.val, by omega⟩) (RingOps.ofField F).zero))
        ⟨M - 1 - k, by omega⟩ (by dsimp only; omega)
      simp only [RingOps.ofField, Bool.not_eq_false', decide_eq_true_eq] at hb
      rwa [show (⟨M - 1 - (M - 1 - k), by omega⟩ : Fin M) = ⟨k, hk⟩ from Fin.ext (by dsimp only; omega)] at hb
    · exact dite_eq_right hk
  · intro hz
    by_contra hne
    have hlt : idx < M := by omega
    have hs := findFirst_spec (fun i : Fin M => !((RingOps.ofField F).eq (p ⟨M - 1 - i.val, by omega⟩) (RingOps.ofField F).zero)) hlt
    simp only [RingOps.ofField, Bool.not_eq_true', decide_eq_false_iff_not] at hs
    have hc := congrArg (fun f : F[X] => f.coeff (M - 1 - idx)) hz
    rw [vecToPoly_coeff, dite_eq_left (by omega), coeff_zero] at hc
    exact hs hc

theorem polyLen_eq_succ_natDegree {M : Nat} (p : Fin M → F) (hp : vecToPoly p ≠ 0) :
    polyLen (RingOps.ofField F) p = (vecToPoly p).natDegree + 1 := by
  have hpos : 0 < polyLen (RingOps.ofField F) p :=
    Nat.pos_of_ne_zero fun h => hp ((polyLen_eq_zero_iff p).mp h)
  set idx := findFirst fun i : Fin M => !((RingOps.ofField F).eq (p ⟨M - 1 - i.val, by omega⟩) (RingOps.ofField F).zero)
  have hlt : idx < M := by unfold polyLen at hpos; omega
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have htop : (vecToPoly p).coeff (M - 1 - idx) ≠ 0 := by
    rw [vecToPoly_coeff, dite_eq_left (by omega)]
    have hs := findFirst_spec (fun i : Fin M => !((RingOps.ofField F).eq (p ⟨M - 1 - i.val, by omega⟩) (RingOps.ofField F).zero)) hlt
    change (!decide (p ⟨M - 1 - idx, by omega⟩ = 0)) = true at hs
    intro hc; rw [hc] at hs; simp at hs
  have hge : M - 1 - idx ≤ (vecToPoly p).natDegree := le_natDegree_of_ne_zero htop
  have hle : (vecToPoly p).natDegree ≤ M - 1 - idx := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [vecToPoly_coeff]
    by_cases hkM : k < M
    · rw [dite_eq_left hkM]
      have hb := findFirst_before (fun i : Fin M => !((RingOps.ofField F).eq (p ⟨M - 1 - i.val, by omega⟩) (RingOps.ofField F).zero))
        ⟨M - 1 - k, by omega⟩ (by dsimp only; omega)
      simp only [RingOps.ofField, Bool.not_eq_false', decide_eq_true_eq] at hb
      rwa [show (⟨M - 1 - (M - 1 - k), by omega⟩ : Fin M) = ⟨k, hkM⟩ from Fin.ext (by dsimp only; omega)] at hb
    · exact dite_eq_right hkM
  unfold polyLen; change M - idx = _; omega

theorem polyLen_eq_one_iff {M : Nat} (p : Fin M → F) :
    polyLen (RingOps.ofField F) p = 1 ↔ vecToPoly p ≠ 0 ∧ (vecToPoly p).natDegree = 0 := by
  by_cases hz : vecToPoly p = 0
  · rw [(polyLen_eq_zero_iff p).mpr hz]; simp [hz]
  · rw [polyLen_eq_succ_natDegree p hz]; simp [hz]

theorem polyLen_ge_two_iff {M : Nat} (p : Fin M → F) :
    2 ≤ polyLen (RingOps.ofField F) p ↔ 1 ≤ (vecToPoly p).natDegree := by
  by_cases hz : vecToPoly p = 0
  · rw [(polyLen_eq_zero_iff p).mpr hz, hz, natDegree_zero]; decide
  · rw [polyLen_eq_succ_natDegree p hz]; omega

private theorem polyDivStep_spec {M : Nat} (b a : Fin M → F) (hb : vecToPoly b ≠ 0) :
    vecToPoly (polyDivStep (RingOps.ofField F) b a) % vecToPoly b = vecToPoly a % vecToPoly b ∧
    (polyLen (RingOps.ofField F) b ≤ polyLen (RingOps.ofField F) a →
      polyLen (RingOps.ofField F) (polyDivStep (RingOps.ofField F) b a) < polyLen (RingOps.ofField F) a) ∧
    (polyLen (RingOps.ofField F) a < polyLen (RingOps.ofField F) b →
      polyDivStep (RingOps.ofField F) b a = a) := by
  set da := polyLen (RingOps.ofField F) a
  set db := polyLen (RingOps.ofField F) b
  have hdb_pos : 0 < db := Nat.pos_of_ne_zero fun h => hb ((polyLen_eq_zero_iff b).mp h)
  have hdb_eq : db = (vecToPoly b).natDegree + 1 := polyLen_eq_succ_natDegree b hb
  by_cases hle : db ≤ da
  · have hda_pos : 0 < da := by omega
    have ha : vecToPoly a ≠ 0 := fun h => hda_pos.ne' ((polyLen_eq_zero_iff a).mpr h)
    have hda_eq : da = (vecToPoly a).natDegree + 1 := polyLen_eq_succ_natDegree a ha
    have hda_lt : da - 1 < M := Nat.lt_of_lt_of_le (by omega) (polyLen_le a)
    have hdb_lt : db - 1 < M := Nat.lt_of_lt_of_le (by omega) (polyLen_le b)
    set shift := da - db
    set factor := a ⟨da - 1, hda_lt⟩ * (b ⟨db - 1, hdb_lt⟩)⁻¹
    have hstep_poly : vecToPoly (polyDivStep (RingOps.ofField F) b a) =
        vecToPoly a - C factor * X ^ shift * vecToPoly b := by
      ext k
      rw [vecToPoly_coeff, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      unfold polyDivStep; dsimp only
      rw [dite_eq_left (⟨hdb_pos, hle⟩ : 0 < db ∧ db ≤ da)]
      dsimp only
      by_cases hk : k < M
      · rw [dite_eq_left hk, vecToPoly_coeff a k, dite_eq_left hk]
        by_cases hs : shift ≤ k
        · rw [dite_eq_left hs, ite_eq_left hs, vecToPoly_coeff b (k - shift), dite_eq_left (by omega)]
          rfl
        · rw [dite_eq_right hs, ite_eq_right hs, mul_zero, sub_zero]
      · rw [dite_eq_right hk, vecToPoly_coeff a k, dite_eq_right hk]
        by_cases hs : shift ≤ k
        · rw [ite_eq_left hs, vecToPoly_coeff b (k - shift)]
          by_cases hks : k - shift < M
          · rw [dite_eq_left hks]
            have hgt : (vecToPoly b).natDegree < k - shift := by
              have : da ≤ M := polyLen_le a; omega
            have hc := coeff_eq_zero_of_natDegree_lt hgt
            rw [vecToPoly_coeff, dite_eq_left hks] at hc
            rw [hc, mul_zero, sub_zero]
          · rw [dite_eq_right hks, mul_zero, sub_zero]
        · rw [ite_eq_right hs, mul_zero, sub_zero]
    have hmod : vecToPoly (polyDivStep (RingOps.ofField F) b a) % vecToPoly b = vecToPoly a % vecToPoly b := by
      have hd : vecToPoly b ∣ (vecToPoly a - C factor * X ^ shift * vecToPoly b) - vecToPoly a :=
        ⟨-(C factor * X ^ shift), by ring⟩
      have hsub : ((vecToPoly a - C factor * X ^ shift * vecToPoly b) - vecToPoly a) % vecToPoly b = 0 :=
        EuclideanDomain.mod_eq_zero.mpr hd
      have h1 := EuclideanDomain.div_add_mod (vecToPoly a - C factor * X ^ shift * vecToPoly b) (vecToPoly b)
      have h2 := EuclideanDomain.div_add_mod (vecToPoly a) (vecToPoly b)
      rw [hstep_poly]
      by_contra hne
      have hd' : vecToPoly b ∣ (vecToPoly a - C factor * X ^ shift * vecToPoly b) % vecToPoly b - vecToPoly a % vecToPoly b := by
        obtain ⟨q, hq⟩ := hd
        refine ⟨q - (vecToPoly a - C factor * X ^ shift * vecToPoly b) / vecToPoly b + vecToPoly a / vecToPoly b, ?_⟩
        linear_combination hq + h1 - h2
      have hlt1 := EuclideanDomain.mod_lt (vecToPoly a - C factor * X ^ shift * vecToPoly b) hb
      have hlt2 := EuclideanDomain.mod_lt (vecToPoly a) hb
      have hle := degree_sub_le ((vecToPoly a - C factor * X ^ shift * vecToPoly b) % vecToPoly b) (vecToPoly a % vecToPoly b)
      have hlt : ((vecToPoly a - C factor * X ^ shift * vecToPoly b) % vecToPoly b - vecToPoly a % vecToPoly b).degree < (vecToPoly b).degree :=
        lt_of_le_of_lt hle (max_lt hlt1 hlt2)
      exact hne (sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hd' hlt))
    refine ⟨hmod, fun _ => ?_, fun h => by omega⟩
    by_cases hz : vecToPoly (polyDivStep (RingOps.ofField F) b a) = 0
    · rw [(polyLen_eq_zero_iff _).mpr hz]; exact hda_pos
    · rw [polyLen_eq_succ_natDegree _ hz]
      have hdeg_lt : (vecToPoly (polyDivStep (RingOps.ofField F) b a)).natDegree < da - 1 := by
        refine (natDegree_lt_iff_degree_lt hz).mpr ((degree_lt_iff_coeff_zero _ _).mpr fun k hk => ?_)
        rw [hstep_poly, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
        have hs : shift ≤ k := by omega
        rw [ite_eq_left hs]
        by_cases heq : k = da - 1
        · subst heq
          have ha_c : (vecToPoly a).coeff (da - 1) = a ⟨da - 1, hda_lt⟩ := by
            rw [vecToPoly_coeff, dite_eq_left hda_lt]
          have hb_c : (vecToPoly b).coeff (da - 1 - shift) = b ⟨db - 1, hdb_lt⟩ := by
            rw [vecToPoly_coeff, dite_eq_left (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          have hb_ne : b ⟨db - 1, hdb_lt⟩ ≠ 0 := by
            rw [← show (vecToPoly b).coeff (db - 1) = b ⟨db - 1, hdb_lt⟩ by rw [vecToPoly_coeff, dite_eq_left hdb_lt],
              show db - 1 = (vecToPoly b).natDegree by omega]
            exact leadingCoeff_ne_zero.mpr hb
          rw [ha_c, hb_c]; dsimp only [factor]; rw [mul_assoc, inv_mul_cancel₀ hb_ne, mul_one, sub_self]
        · have hgt_a : (vecToPoly a).natDegree < k := by omega
          have hgt_b : (vecToPoly b).natDegree < k - shift := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt_a, coeff_eq_zero_of_natDegree_lt hgt_b, mul_zero, sub_zero]
      omega
  · have hsame : polyDivStep (RingOps.ofField F) b a = a := by
      unfold polyDivStep; dsimp only; exact dite_eq_right (fun h => hle h.2)
    rw [hsame]; exact ⟨rfl, fun h => (hle h).elim, fun _ => rfl⟩

theorem polyMod_spec {M : Nat} (a b : Fin M → F) (hb : vecToPoly b ≠ 0) :
    vecToPoly (polyMod (RingOps.ofField F) a b) = vecToPoly a % vecToPoly b ∧
    polyLen (RingOps.ofField F) (polyMod (RingOps.ofField F) a b) < polyLen (RingOps.ofField F) b := by
  have aux : ∀ t : Nat,
      vecToPoly (polyModIter (RingOps.ofField F) b a t) % vecToPoly b = vecToPoly a % vecToPoly b ∧
      (polyLen (RingOps.ofField F) (polyModIter (RingOps.ofField F) b a t) < polyLen (RingOps.ofField F) b ∨
       polyLen (RingOps.ofField F) (polyModIter (RingOps.ofField F) b a t) + t ≤ polyLen (RingOps.ofField F) a) := by
    intro t; induction t with
    | zero => exact ⟨rfl, Or.inr le_rfl⟩
    | succ t ih =>
      obtain ⟨hm, hdec, hkeep⟩ := polyDivStep_spec b (polyModIter (RingOps.ofField F) b a t) hb
      refine ⟨hm.trans ih.1, ?_⟩
      rcases ih.2 with hlt | hbd
      · left; rwa [polyModIter, hkeep hlt]
      · by_cases hle : polyLen (RingOps.ofField F) b ≤ polyLen (RingOps.ofField F) (polyModIter (RingOps.ofField F) b a t)
        · right; have := hdec hle; unfold polyModIter; omega
        · left; have hlt : polyLen (RingOps.ofField F) (polyModIter (RingOps.ofField F) b a t) < polyLen (RingOps.ofField F) b := by omega
          rwa [polyModIter, hkeep hlt]
  obtain ⟨hm, hbd⟩ := aux M
  have hlt : polyLen (RingOps.ofField F) (polyMod (RingOps.ofField F) a b) < polyLen (RingOps.ofField F) b := by
    have haM := polyLen_le a
    have hbpos : 0 < polyLen (RingOps.ofField F) b := Nat.pos_of_ne_zero fun h => hb ((polyLen_eq_zero_iff b).mp h)
    rcases hbd with h | h
    · exact h
    · change polyLen (RingOps.ofField F) (polyMod (RingOps.ofField F) a b) + M ≤ _ at h; omega
  have hdeg : (vecToPoly (polyMod (RingOps.ofField F) a b)).degree < (vecToPoly b).degree := by
    by_cases hz : vecToPoly (polyMod (RingOps.ofField F) a b) = 0
    · rw [hz, degree_zero]; exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hb)
    · rw [degree_eq_natDegree hz, degree_eq_natDegree hb]
      rw [polyLen_eq_succ_natDegree _ hz, polyLen_eq_succ_natDegree b hb] at hlt
      exact_mod_cast (show _ < _ by omega)
  exact ⟨(mod_eq_self_iff hb |>.mpr hdeg).symm.trans hm, hlt⟩

theorem polyGcd_dvd_iff {M : Nat} (a b d : Fin M → F) :
    ∀ g : F[X], (g ∣ vecToPoly (polyGcd (RingOps.ofField F) a b) ↔ g ∣ vecToPoly a ∧ g ∣ vecToPoly b) := by
  have _ := d
  have aux : ∀ t : Nat,
      (∀ g : F[X], g ∣ vecToPoly (polyGcdIter (RingOps.ofField F) (a, b) t).1 ∧
          g ∣ vecToPoly (polyGcdIter (RingOps.ofField F) (a, b) t).2 ↔
          g ∣ vecToPoly a ∧ g ∣ vecToPoly b) ∧
      (polyLen (RingOps.ofField F) (polyGcdIter (RingOps.ofField F) (a, b) t).2 = 0 ∨
       polyLen (RingOps.ofField F) (polyGcdIter (RingOps.ofField F) (a, b) t).2 + t ≤ M) := by
    intro t; induction t with
    | zero => exact ⟨fun _ => Iff.rfl, Or.inr (by change polyLen (RingOps.ofField F) b + 0 ≤ M; rw [Nat.add_zero]; exact polyLen_le b)⟩
    | succ t ih =>
      simp only [polyGcdIter, polyGcdStep]
      set st := polyGcdIter (RingOps.ofField F) (a, b) t
      by_cases hz : polyLen (RingOps.ofField F) st.2 = 0
      · rw [ite_eq_left hz]; exact ⟨ih.1, Or.inl hz⟩
      · rw [ite_eq_right hz]
        have hst2 : vecToPoly st.2 ≠ 0 := fun h => hz ((polyLen_eq_zero_iff _).mpr h)
        obtain ⟨hmod, hlt⟩ := polyMod_spec st.1 st.2 hst2
        refine ⟨fun g => ?_, ?_⟩
        · rw [hmod, ← ih.1 g]
          have hdiv := EuclideanDomain.div_add_mod (vecToPoly st.1) (vecToPoly st.2)
          constructor
          · rintro ⟨h2, hr⟩; refine ⟨?_, h2⟩
            rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left h2 _) hr
          · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩
            have heq : vecToPoly st.1 % vecToPoly st.2 = vecToPoly st.1 - vecToPoly st.2 * (vecToPoly st.1 / vecToPoly st.2) :=
              eq_sub_of_add_eq' hdiv
            rw [heq]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
        · rcases ih.2 with h0 | hbd
          · exact (hz h0).elim
          · right; change polyLen (RingOps.ofField F) (polyMod (RingOps.ofField F) st.1 st.2) + (t + 1) ≤ M; omega
  obtain ⟨hdvd, hbd⟩ := aux (M + 1)
  have h2zero : vecToPoly (polyGcdIter (RingOps.ofField F) (a, b) (M + 1)).2 = 0 := by
    rcases hbd with h0 | hle
    · exact (polyLen_eq_zero_iff _).mp h0
    · omega
  intro g
  rw [polyGcd, ← hdvd g, h2zero, and_iff_left (dvd_zero g)]

theorem polyFrobStep_spec {M : Nat} (f a : Fin M → F) (hf : vecToPoly f ≠ 0) :
    vecToPoly (polyFrobStep (RingOps.ofField F) f a) = (vecToPoly a) ^ 2 % vecToPoly f := by
  let fPad : Fin (2 * M) → F := fun i => if hi : i.val < M then f ⟨i.val, hi⟩ else 0
  have hfPad : vecToPoly fPad = vecToPoly f := by
    ext k; rw [vecToPoly_coeff, vecToPoly_coeff]
    by_cases hk : k < M
    · rw [dite_eq_left (by omega), dite_eq_left hk]; dsimp only [fPad]; exact dite_eq_left hk
    · rw [dite_eq_right hk]; by_cases h2 : k < 2 * M
      · rw [dite_eq_left h2]; dsimp only [fPad]; exact dite_eq_right hk
      · exact dite_eq_right h2
  have hfPad_ne : vecToPoly fPad ≠ 0 := hfPad ▸ hf
  obtain ⟨hmod, _⟩ := polyMod_spec (polyMul (RingOps.ofField F) a a) fPad hfPad_ne
  rw [hfPad, vecToPoly_mul, ← sq] at hmod
  rw [← hmod]; ext k
  rw [vecToPoly_coeff, vecToPoly_coeff]
  by_cases hk : k < M
  · rw [dite_eq_left hk, dite_eq_left (by omega)]; rfl
  · rw [dite_eq_right hk]
    symm
    have hcoeff : (vecToPoly (polyMod (RingOps.ofField F) (polyMul (RingOps.ofField F) a a) fPad)).coeff k = 0 := by
      rw [hmod]
      have hdeg := EuclideanDomain.mod_lt ((vecToPoly a) ^ 2) hf
      by_cases hmz : (vecToPoly a) ^ 2 % vecToPoly f = 0
      · simp [hmz]
      · refine coeff_eq_zero_of_natDegree_lt ?_
        have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hf (by simp [vecToPoly])
        have hlt1 : ((vecToPoly a) ^ 2 % vecToPoly f).natDegree < (vecToPoly f).natDegree := by
          have hd : ((vecToPoly a) ^ 2 % vecToPoly f).degree < (vecToPoly f).degree := hdeg
          rw [degree_eq_natDegree hmz, degree_eq_natDegree hf] at hd
          exact WithBot.coe_lt_coe.mp hd
        have hlt2 := vecToPoly_natDegree_lt f hM
        omega
    rwa [vecToPoly_coeff] at hcoeff

omit [DecidableEq F] in
private theorem poly_mod_mod {M : Nat} (u f : F[X]) (hf : f ≠ 0) : u % f % f = u % f := by
  let _ := M; exact (mod_eq_self_iff hf).mpr (EuclideanDomain.mod_lt u hf)

theorem polyFrobPow_spec {M : Nat} (f a : Fin M → F) (hf : vecToPoly f ≠ 0) (k : Nat) :
    vecToPoly (polyFrobPow (RingOps.ofField F) f a k) % vecToPoly f =
      (vecToPoly a) ^ (2 ^ k) % vecToPoly f := by
  induction k with
  | zero => simp [polyFrobPow]
  | succ k ih =>
    rw [polyFrobPow, polyFrobStep_spec f _ hf, poly_mod_mod (M := 0) _ _ hf, sq, pow_succ, pow_mul, sq]
    rw [mul_mod, ih, ← mul_mod]

theorem polyTrace_spec {M : Nat} (h : Nat) (f : Fin M → F) (r : F)
    (hM : 1 < M) (hf : vecToPoly f ≠ 0) :
    vecToPoly (polyTrace (RingOps.ofField F) h f r) % vecToPoly f =
      (∑ i ∈ Finset.range h, (C r * X) ^ (2 ^ i)) % vecToPoly f := by
  have aux : ∀ k : Nat,
      vecToPoly (polyTraceIter (RingOps.ofField F) f (polyScale (RingOps.ofField F) r (polyX (RingOps.ofField F) M)) k).1 % vecToPoly f =
        (∑ i ∈ Finset.range k, (C r * X) ^ (2 ^ i)) % vecToPoly f ∧
      vecToPoly (polyTraceIter (RingOps.ofField F) f (polyScale (RingOps.ofField F) r (polyX (RingOps.ofField F) M)) k).2 % vecToPoly f =
        (C r * X) ^ (2 ^ k) % vecToPoly f := by
    intro k; induction k with
    | zero =>
      simp only [polyTraceIter, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        vecToPoly_zero, (polyMod_spec _ f hf).1, vecToPoly_scale, vecToPoly_X hM]
      exact ⟨trivial, poly_mod_mod (M := 0) _ _ hf⟩
    | succ k ih =>
      simp only [polyTraceIter, vecToPoly_add, polyFrobStep_spec f _ hf, Finset.sum_range_succ]
      constructor
      · rw [add_mod, ih.1, ih.2, ← add_mod]
      · rw [poly_mod_mod (M := 0) _ _ hf, sq, mul_mod, ih.2, ← mul_mod, pow_succ, pow_mul, sq]
  exact (aux h).1

end PolyVec

/-! ### Cantor–Zassenhaus root finding in characteristic 2 -/

section CZRoots

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem frobenius_poly_eval [CharP F 2] {h : Nat} (hcard : Fintype.card F = 2 ^ h) (a : F) :
    a ^ (2 ^ h) + a = 0 := by
  have h1 : a ^ (2 ^ h) = a := by
    rw [← hcard]; exact FiniteField.pow_card a
  rw [h1]; exact CharTwo.add_self_eq_zero a

omit [DecidableEq F] in
theorem trace_eval_zero_or_one [CharP F 2] {h : Nat} (hcard : Fintype.card F = 2 ^ h) (x : F) :
    (∑ i ∈ Finset.range h, x ^ (2 ^ i)) = 0 ∨ (∑ i ∈ Finset.range h, x ^ (2 ^ i)) = 1 := by
  set T := ∑ i ∈ Finset.range h, x ^ (2 ^ i)
  have hsq : T ^ 2 + T = 0 := by
    have h2 : T ^ 2 = ∑ i ∈ Finset.range h, x ^ (2 ^ (i + 1)) := by
      have hsum_sq : ∀ (n : Nat) (g : Nat → F), (∑ i ∈ Finset.range n, g i) ^ 2 = ∑ i ∈ Finset.range n, (g i) ^ 2 := by
        intro n g; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sq, ih]
          have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
          rw [htwo, zero_mul, zero_mul, add_zero]
      exact (hsum_sq h fun i => x ^ (2 ^ i)).trans (Finset.sum_congr rfl fun i _ => by rw [← pow_mul, pow_succ])
    have hshift : ∑ i ∈ Finset.range h, x ^ (2 ^ (i + 1)) =
        (∑ i ∈ Finset.range (h + 1), x ^ (2 ^ i)) - x ^ (2 ^ 0) := by
      rw [Finset.sum_range_succ', add_sub_cancel_right]
    rw [h2, hshift, Finset.sum_range_succ, pow_zero, pow_one, add_sub_assoc]
    have hadd : T + (x ^ 2 ^ h - x) + T = x ^ 2 ^ h + x := by
      rw [CharTwo.sub_eq_add, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    rw [hadd]
    exact frobenius_poly_eval hcard x
  have hmul : T * (T + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · right; exact CharTwo.add_eq_zero.mp h1

omit [Fintype F] [DecidableEq F] in
/-- Trace is additive in characteristic 2. -/
theorem trace_add [CharP F 2] (h : Nat) (x y : F) :
    (∑ i ∈ Finset.range h, (x + y) ^ (2 ^ i)) =
      (∑ i ∈ Finset.range h, x ^ (2 ^ i)) + (∑ i ∈ Finset.range h, y ^ (2 ^ i)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have aux : ∀ n : Nat, (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq]
      have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      rw [htwo, zero_mul, zero_mul, add_zero]
  exact aux i

/-- Trace is not identically zero on `𝔽_{2^h}` for `h ≥ 1`. -/
theorem exists_trace_ne_zero [CharP F 2] {h : Nat} (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h) :
    ∃ r : F, (∑ i ∈ Finset.range h, r ^ (2 ^ i)) ≠ 0 := by
  let P : F[X] := ∑ i ∈ Finset.range h, X ^ (2 ^ i)
  have hdeg : P.natDegree = 2 ^ (h - 1) := by
    have hsplit : P = (∑ i ∈ Finset.range (h - 1), X ^ (2 ^ i)) + X ^ (2 ^ (h - 1)) := by
      dsimp only [P]; rw [← Finset.sum_range_succ, Nat.sub_add_cancel hh]
    rw [hsplit]
    have hlt : (∑ i ∈ Finset.range (h - 1), (X : F[X]) ^ (2 ^ i)).degree < (X ^ (2 ^ (h - 1)) : F[X]).degree := by
      rw [degree_X_pow]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [degree_X_pow]
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hi
    rw [natDegree_add_eq_right_of_degree_lt hlt, natDegree_X_pow]
  have hPne : P ≠ 0 := by
    intro hz
    have hc : P.coeff (2 ^ (h - 1)) = 1 := by
      dsimp only [P]; rw [finsetSum_coeff, Finset.sum_eq_single (h - 1)]
      · simp [coeff_X_pow]
      · intro i _ hne; simp [coeff_X_pow, Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_range.mpr (by omega))).elim
    rw [hz, coeff_zero] at hc; exact zero_ne_one hc
  by_contra hall; push Not at hall
  have hsub : (Finset.univ : Finset F) ⊆ P.roots.toFinset := fun r _ => by
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
    simpa only [P, eval_finsetSum, eval_pow, eval_X] using hall r
  have h1 : 2 ^ h ≤ 2 ^ (h - 1) := by
    calc 2 ^ h = (Finset.univ : Finset F).card := by rw [Finset.card_univ, hcard]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
      _ = 2 ^ (h - 1) := hdeg
  have h2 : 2 ^ (h - 1) < 2 ^ h := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  omega

/-- For distinct `a ≠ b`, exactly half of `r ∈ 𝔽_{2^h}` satisfy `Tr(r * (a - b)) = 0`. -/
theorem trace_zero_count_eq [CharP F 2] {h : Nat} (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    {d : F} (hd : d ≠ 0) :
    2 * eventCount F (fun r => (∑ i ∈ Finset.range h, (r * d) ^ (2 ^ i)) = 0) = Fintype.card F := by
  obtain ⟨r₁, hr₁⟩ := exists_trace_ne_zero (F := F) hh hcard
  let s := r₁ * d⁻¹
  have hs : (∑ i ∈ Finset.range h, (s * d) ^ (2 ^ i)) ≠ 0 := by
    rwa [show s * d = r₁ by simp [s, mul_assoc, inv_mul_cancel₀ hd]]
  have hflip (r : F) : (∑ i ∈ Finset.range h, ((r + s) * d) ^ (2 ^ i)) = 0 ↔
      (∑ i ∈ Finset.range h, (r * d) ^ (2 ^ i)) ≠ 0 := by
    rw [add_mul, trace_add]
    have htr := trace_eval_zero_or_one hcard (r * d)
    have hts := trace_eval_zero_or_one hcard (s * d)
    rcases hts with h0 | h1
    · exact (hs h0).elim
    · rw [h1]; rcases htr with hr0 | hr1
      · simp [hr0]
      · simp [hr1, CharTwo.add_self_eq_zero]
  let S0 := (Finset.univ : Finset F).filter (fun r => (∑ i ∈ Finset.range h, (r * d) ^ (2 ^ i)) = 0)
  let S1 := (Finset.univ : Finset F).filter (fun r => (∑ i ∈ Finset.range h, (r * d) ^ (2 ^ i)) ≠ 0)
  have hcard_eq : S0.card = S1.card := by
    refine Finset.card_bij (fun r _ => r + s) ?_ ?_ ?_
    · intro r hr; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      intro hz; exact (hflip r).mp hz hr
    · intro r1 _ r2 _ he; exact add_right_cancel he
    · intro r hr; refine ⟨r + s, ?_, by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (hflip r).mpr hr
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun r => (∑ i ∈ Finset.range h, (r * d) ^ (2 ^ i)) = 0)
  simp only [Finset.card_univ] at htot
  have hev : eventCount F (fun r => (∑ i ∈ Finset.range h, (r * d) ^ (2 ^ i)) = 0) = S0.card := by
    unfold eventCount; congr 1; ext r; simp [S0]
  rw [hev]
  change S0.card + S1.card = Fintype.card F at htot
  omega

/-- Union bound for `SeparatesAll`: fails on at most `S.card ^ 2 / 2^t` fraction of tuples `rs`. -/
theorem separatesAll_fail_count [CharP F 2] {h t : Nat} (hh : 0 < h)
    (hcard : Fintype.card F = 2 ^ h) (S : Finset F) :
    2 ^ t * eventCount (Fin t → F) (fun rs => ¬ SeparatesAll h rs S) ≤
      S.card ^ 2 * Fintype.card (Fin t → F) := by
  classical
  let badPair (p : F × F) (rs : Fin t → F) : Prop :=
    p.1 ≠ p.2 ∧ ∀ k : Fin t, (∑ i ∈ Finset.range h, (rs k * (p.1 - p.2)) ^ (2 ^ i)) = 0
  have hsub : eventCount (Fin t → F) (fun rs => ¬ SeparatesAll h rs S) ≤
      ∑ p ∈ S ×ˢ S, eventCount (Fin t → F) (badPair p) := by
    have hf : (Finset.univ.filter fun rs : Fin t → F => ¬ SeparatesAll h rs S) ⊆
        (S ×ˢ S).biUnion fun p => Finset.univ.filter (badPair p) := by
      intro rs hrs
      have hrs' : ¬ SeparatesAll h rs S := (Finset.mem_filter.mp hrs).2
      unfold SeparatesAll at hrs'
      push Not at hrs'
      obtain ⟨a, ha, b, hb, hne, hall⟩ := hrs'
      exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hall⟩⟩
    have h1 : eventCount (Fin t → F) (fun rs => ¬ SeparatesAll h rs S) =
        (Finset.univ.filter fun rs : Fin t → F => ¬ SeparatesAll h rs S).card := by
      unfold eventCount; congr 1; ext rs; simp
    have h2 : ∀ p, (Finset.univ.filter (badPair p)).card = eventCount (Fin t → F) (badPair p) := fun p => by
      unfold eventCount; congr 1; ext rs; simp
    rw [h1]
    exact (Finset.card_le_card hf).trans (Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun p _ => h2 p)))
  have hpair (p : F × F) : 2 ^ t * eventCount (Fin t → F) (badPair p) ≤ Fintype.card (Fin t → F) := by
    by_cases hne : p.1 = p.2
    · have : eventCount (Fin t → F) (badPair p) = 0 := by
        simp [eventCount, badPair, hne]
      rw [this, mul_zero]; exact Nat.zero_le _
    · let A0 := Finset.univ.filter fun r : F => (∑ i ∈ Finset.range h, (r * (p.1 - p.2)) ^ (2 ^ i)) = 0
      have hA0 : 2 * A0.card = Fintype.card F := by
        have := trace_zero_count_eq hh hcard (sub_ne_zero.mpr hne)
        rwa [show eventCount F (fun r => (∑ i ∈ Finset.range h, (r * (p.1 - p.2)) ^ (2 ^ i)) = 0) = A0.card by
          unfold eventCount; congr 1; ext r; simp [A0]] at this
      have heq : eventCount (Fin t → F) (badPair p) = A0.card ^ t := by
        have hfs : (Finset.univ.filter (badPair p)) = Fintype.piFinset fun _ : Fin t => A0 := by
          ext rs; simp [badPair, hne, A0, Fintype.mem_piFinset]
        rw [show eventCount (Fin t → F) (badPair p) = (Finset.univ.filter (badPair p)).card by
          unfold eventCount; congr 1; ext rs; simp, hfs, Fintype.card_piFinset]; simp
      rw [heq, ← mul_pow, hA0, Fintype.card_fun, Fintype.card_fin]
  calc 2 ^ t * eventCount (Fin t → F) (fun rs => ¬ SeparatesAll h rs S)
      ≤ ∑ p ∈ S ×ˢ S, 2 ^ t * eventCount (Fin t → F) (badPair p) := by
        rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hsub
    _ ≤ ∑ _ ∈ S ×ˢ S, Fintype.card (Fin t → F) := Finset.sum_le_sum fun p _ => hpair p
    _ = S.card ^ 2 * Fintype.card (Fin t → F) := by simp [sq]

/-- Helper: a polynomial `p` splits completely into distinct linear factors over a `Finset S`. -/
private def IsRootPoly (S : Finset F) (p : F[X]) : Prop :=
  p ≠ 0 ∧ p.natDegree = S.card ∧ ∀ a : F, a ∈ S ↔ (X - C a) ∣ p

private theorem isRootPoly_of_gcd_frob [CharP F 2] {h : Nat} (hcard : Fintype.card F = 2 ^ h)
    {f g : F[X]} (hf : f ≠ 0) (hg : ∀ d : F[X], d ∣ g ↔ d ∣ f ∧ d ∣ (X ^ (2 ^ h) + X)) :
    IsRootPoly f.roots.toFinset g := by
  have hgne : g ≠ 0 := by
    intro hz
    have hd := (hg g).mp dvd_rfl
    rw [hz] at hd
    exact hf (zero_dvd_iff.mp hd.1)
  have hmem : ∀ a : F, a ∈ f.roots.toFinset ↔ (X - C a) ∣ g := fun a => by
    rw [hg, Multiset.mem_toFinset, mem_roots hf, dvd_iff_isRoot, dvd_iff_isRoot, IsRoot.def,
      IsRoot.def, eval_add, eval_pow, eval_X, frobenius_poly_eval hcard a]
    simp
  refine ⟨hgne, ?_, hmem⟩
  let P : F[X] := ∏ a ∈ f.roots.toFinset, (X - C a)
  have hPmon : P.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hPdeg : P.natDegree = f.roots.toFinset.card := by
    rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a]
    simp
  have hP_dvd_g : P ∣ g := Finset.prod_dvd_of_coprime
    (fun a _ b _ hne => pairwise_coprime_X_sub_C (fun x y h => h) hne)
    (fun a ha => (hmem a).mp ha)
  have hg_dvd_frob : g ∣ X ^ (2 ^ h) + X := ((hg g).mp dvd_rfl).2
  let Q : F[X] := ∏ a ∈ (Finset.univ \ f.roots.toFinset), (X - C a)
  have hPQ : P * Q ∣ X ^ (2 ^ h) + X := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    exact Finset.prod_dvd_of_coprime
      (fun a _ b _ hne => pairwise_coprime_X_sub_C (fun x y h => h) hne)
      (fun a _ => dvd_iff_isRoot.mpr (by simpa [IsRoot.def] using frobenius_poly_eval hcard a))
  have hfr_deg : (X ^ (2 ^ h) + X : F[X]).natDegree = 2 ^ h := by
    have hh : h ≠ 0 := fun h0 => by subst h0; have := Fintype.one_lt_card (α := F); omega
    have hgt : 1 < 2 ^ h := Nat.one_lt_two_pow hh
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X, degree_X_pow]; exact_mod_cast hgt),
      natDegree_X_pow]
  have hPQ_deg : (P * Q).natDegree = 2 ^ h := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _),
      natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a]
    simp [hcard]
  have hfr_ne : (X ^ (2 ^ h) + X : F[X]) ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hfr_deg; exact (Nat.two_pow_pos h).ne hfr_deg
  have hcop : IsCoprime g Q := by
    refine IsCoprime.prod_right fun a ha => ?_
    rw [Finset.mem_sdiff] at ha
    have hnd : ¬ (X - C a) ∣ g := fun hd => ha.2 ((hmem a).mpr hd)
    exact ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hnd).symm
  have hfr_dvd_PQ : X ^ (2 ^ h) + X ∣ P * Q := by
    obtain ⟨c, hc⟩ := hPQ
    have hcne : c ≠ 0 := fun h0 => hfr_ne (by rw [hc, h0, mul_zero])
    have hcdeg : c.natDegree = 0 := by
      rw [hc, natDegree_mul (hPmon.mul (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a)).ne_zero hcne,
        hPQ_deg] at hfr_deg
      omega
    rw [eq_C_of_natDegree_eq_zero hcdeg] at hc
    have hc0 : c.coeff 0 ≠ 0 := fun h0 => hcne (by
      rw [eq_C_of_natDegree_eq_zero hcdeg, h0, map_zero])
    exact ⟨C (c.coeff 0)⁻¹, by rw [hc, mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, mul_one]⟩
  have hg_dvd_P : g ∣ P := hcop.dvd_of_dvd_mul_right (hg_dvd_frob.trans hfr_dvd_PQ)
  exact le_antisymm ((natDegree_le_of_dvd hg_dvd_P hPmon.ne_zero).trans_eq hPdeg)
    (hPdeg.symm.le.trans (natDegree_le_of_dvd hP_dvd_g hgne))

private theorem isRootPoly_split [CharP F 2] {h : Nat} (hcard : Fintype.card F = 2 ^ h)
    {S : Finset F} {g p0 p1 rhs : F[X]} (hg : IsRootPoly S g)
    (hrhs : rhs % g = (∑ _i ∈ Finset.range h, (C (0 : F) * X) ^ 0) % g → True)
    (r : F) (htr : rhs % g = (∑ i ∈ Finset.range h, (C r * X) ^ (2 ^ i)) % g)
    (hp0 : ∀ d : F[X], d ∣ p0 ↔ d ∣ g ∧ d ∣ rhs)
    (hp1 : ∀ d : F[X], d ∣ p1 ↔ d ∣ g ∧ d ∣ (rhs + 1)) :
    let S0 := S.filter fun a => (∑ i ∈ Finset.range h, (r * a) ^ (2 ^ i)) = 0
    let S1 := S.filter fun a => (∑ i ∈ Finset.range h, (r * a) ^ (2 ^ i)) ≠ 0
    IsRootPoly S0 p0 ∧ IsRootPoly S1 p1 := by
  let _ := hrhs
  set S0 := S.filter fun a => (∑ i ∈ Finset.range h, (r * a) ^ (2 ^ i)) = 0
  set S1 := S.filter fun a => (∑ i ∈ Finset.range h, (r * a) ^ (2 ^ i)) ≠ 0
  have heval_rhs (a : F) (ha : a ∈ S) : rhs.eval a = ∑ i ∈ Finset.range h, (r * a) ^ (2 ^ i) := by
    have hga : g.eval a = 0 := dvd_iff_isRoot.mp ((hg.2.2 a).mp ha)
    have hev (u : F[X]) : (u % g).eval a = u.eval a := by
      have hd := EuclideanDomain.div_add_mod u g
      have := congrArg (eval a) hd
      simp only [eval_add, eval_mul, hga, zero_mul, zero_add] at this
      exact this
    rw [← hev rhs, htr, hev]
    simp [eval_finsetSum]
  have hm0 (a : F) : a ∈ S0 ↔ (X - C a) ∣ p0 := by
    rw [hp0, ← hg.2.2 a, dvd_iff_isRoot, IsRoot.def]
    simp only [S0, Finset.mem_filter]
    exact and_congr_right fun ha => by rw [heval_rhs a ha]
  have hm1 (a : F) : a ∈ S1 ↔ (X - C a) ∣ p1 := by
    rw [hp1, ← hg.2.2 a, dvd_iff_isRoot, IsRoot.def, eval_add, eval_one]
    simp only [S1, Finset.mem_filter]
    refine and_congr_right fun ha => ?_
    rw [heval_rhs a ha]
    rcases trace_eval_zero_or_one hcard (r * a) with h0 | h1
    · simp [h0]
    · simp [h1, CharTwo.add_self_eq_zero]
  have hP0_dvd : (∏ a ∈ S0, (X - C a)) ∣ p0 := Finset.prod_dvd_of_coprime
    (fun a _ b _ hne => pairwise_coprime_X_sub_C (fun x y h => h) hne) fun a ha => (hm0 a).mp ha
  have hP1_dvd : (∏ a ∈ S1, (X - C a)) ∣ p1 := Finset.prod_dvd_of_coprime
    (fun a _ b _ hne => pairwise_coprime_X_sub_C (fun x y h => h) hne) fun a ha => (hm1 a).mp ha
  have hp0_ne : p0 ≠ 0 := fun hz => hg.1 (zero_dvd_iff.mp ((hp0 0).mp (hz ▸ dvd_rfl)).1)
  have hp1_ne : p1 ≠ 0 := fun hz => hg.1 (zero_dvd_iff.mp ((hp1 0).mp (hz ▸ dvd_rfl)).1)
  have hcop : IsCoprime p0 p1 := by
    obtain ⟨u, hu⟩ := ((hp0 p0).mp dvd_rfl).2
    obtain ⟨v, hv⟩ := ((hp1 p1).mp dvd_rfl).2
    refine ⟨u, v, ?_⟩
    rw [mul_comm u, ← hu, mul_comm v, ← hv, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hprod_dvd : p0 * p1 ∣ g := hcop.mul_dvd ((hp0 p0).mp dvd_rfl).1 ((hp1 p1).mp dvd_rfl).1
  have hsum_deg : p0.natDegree + p1.natDegree ≤ S.card := by
    rw [← natDegree_mul hp0_ne hp1_ne, ← hg.2.1]; exact natDegree_le_of_dvd hprod_dvd hg.1
  have hd0 : S0.card ≤ p0.natDegree := by
    have := natDegree_le_of_dvd hP0_dvd hp0_ne
    rwa [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a, Finset.sum_congr rfl (fun _ _ => natDegree_X_sub_C _),
      Finset.sum_const, smul_eq_mul, mul_one] at this
  have hd1 : S1.card ≤ p1.natDegree := by
    have := natDegree_le_of_dvd hP1_dvd hp1_ne
    rwa [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a, Finset.sum_congr rfl (fun _ _ => natDegree_X_sub_C _),
      Finset.sum_const, smul_eq_mul, mul_one] at this
  have hcard_sum : S0.card + S1.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) _
  exact ⟨⟨hp0_ne, by omega, hm0⟩, ⟨hp1_ne, by omega, hm1⟩⟩

omit [Fintype F] [DecidableEq F] in
private theorem isRootPoly_root_of_card_one {p : F[X]} {a : F}
    (hp : IsRootPoly {a} p) {M : Nat} (v : Fin M → F) (hv : vecToPoly v = p)
    (h0 : 0 < M) (h1 : 1 < M) :
    -(v ⟨0, h0⟩ * (v ⟨1, h1⟩)⁻¹) = a := by
  have hd1 : p.natDegree = 1 := by simpa using hp.2.1
  have hroot : p.eval a = 0 := dvd_iff_isRoot.mp ((hp.2.2 a).mp (Finset.mem_singleton_self a))
  have hexp : p = C (p.coeff 1) * X + C (p.coeff 0) := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hc1 : p.coeff 1 = v ⟨1, h1⟩ := by rw [← hv, vecToPoly_coeff, dite_eq_left h1]
  have hc0 : p.coeff 0 = v ⟨0, h0⟩ := by rw [← hv, vecToPoly_coeff, dite_eq_left h0]
  have hne : v ⟨1, h1⟩ ≠ 0 := by
    rw [← hc1, ← hd1]; exact leadingCoeff_ne_zero.mpr hp.1
  rw [hexp, eval_add, eval_mul, eval_C, eval_C, eval_X, hc1, hc0] at hroot
  have : v ⟨1, h1⟩ * a = -v ⟨0, h0⟩ := eq_neg_of_add_eq_zero_left hroot
  calc -(v ⟨0, h0⟩ * (v ⟨1, h1⟩)⁻¹) = (-v ⟨0, h0⟩) * (v ⟨1, h1⟩)⁻¹ := by ring
    _ = v ⟨1, h1⟩ * a * (v ⟨1, h1⟩)⁻¹ := by rw [this]
    _ = a := by rw [mul_comm (v ⟨1, h1⟩), mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Invariant for `czIter`: active entries correspond to pairwise disjoint nonempty
subsets whose union equals `S`, with no two elements separated by `rs[0..k-1]` in the
same bucket. -/
private def CZInv (h M t : Nat) (rs : Fin t → F) (S : Finset F) (k : Nat)
    (st : Fin M → Option (Fin M → F)) : Prop :=
  (∀ i : Fin M, ∀ p, st i = some p → ∃ B : Finset F, B.Nonempty ∧ IsRootPoly B (vecToPoly p)) ∧
  (∀ i : Fin M, ∀ p, st i = some p → ∀ a ∈ (vecToPoly p).roots.toFinset, a ∈ S) ∧
  (∀ a ∈ S, ∃! i : Fin M, ∃ p, st i = some p ∧ (X - C a) ∣ vecToPoly p) ∧
  (∀ i : Fin M, ∀ p, st i = some p → ∀ a b : F,
    (X - C a) ∣ vecToPoly p → (X - C b) ∣ vecToPoly p →
    ∀ j : Fin t, j.val < k → (∑ e ∈ Finset.range h, (rs j * (a - b)) ^ (2 ^ e)) = 0)

private theorem czRoots_spec_aux [CharP F 2] {h M t : Nat} (_hh : 0 < h)
    (hcard : Fintype.card F = 2 ^ h) (rs : Fin t → F) (f : Fin M → F)
    (hf2 : 2 ≤ polyLen (RingOps.ofField F) f) :
    let S := (vecToPoly f).roots.toFinset
    let out := czRoots (RingOps.ofField F) h rs f
    (∀ i a, out i = some a → a ∈ S) ∧
    (∀ i j a, out i = some a → out j = some a → i = j) ∧
    (SeparatesAll h rs S → ∀ a ∈ S, ∃ i, out i = some a) := by
  have hM : 1 < M := by have := polyLen_le f; omega
  have hf_ne : vecToPoly f ≠ 0 := fun hz => by rw [(polyLen_eq_zero_iff f).mpr hz] at hf2; omega
  let xp := polyFrobPow (RingOps.ofField F) f (polyX (RingOps.ofField F) M) h
  let g := polyGcd (RingOps.ofField F) f (polyAdd (RingOps.ofField F) xp (polyX (RingOps.ofField F) M))
  have hxp : vecToPoly xp % vecToPoly f = X ^ (2 ^ h) % vecToPoly f := by
    have := polyFrobPow_spec f (polyX (RingOps.ofField F) M) hf_ne h
    rwa [vecToPoly_X hM] at this
  have hg_dvd : ∀ d : F[X], d ∣ vecToPoly g ↔ d ∣ vecToPoly f ∧ d ∣ (X ^ (2 ^ h) + X) := by
    intro d
    rw [polyGcd_dvd_iff f _ f d, vecToPoly_add, vecToPoly_X hM]
    refine and_congr_right fun hdf => ?_
    have hmod_eq : (vecToPoly xp + X) % vecToPoly f = (X ^ (2 ^ h) + X) % vecToPoly f := by
      rw [add_mod, hxp, ← add_mod]
    have hiff (u v : F[X]) (hm : u % vecToPoly f = v % vecToPoly f) : d ∣ u ↔ d ∣ v := by
      have hu := EuclideanDomain.div_add_mod u (vecToPoly f)
      have hv := EuclideanDomain.div_add_mod v (vecToPoly f)
      constructor
      · intro hdu; rw [← hv, ← hm]
        have hr : d ∣ u % vecToPoly f := by
          rw [eq_sub_of_add_eq' hu]; exact dvd_sub hdu (dvd_mul_of_dvd_left hdf _)
        exact dvd_add (dvd_mul_of_dvd_left hdf _) hr
      · intro hdv; rw [← hu, hm]
        have hr : d ∣ v % vecToPoly f := by
          rw [eq_sub_of_add_eq' hv]; exact dvd_sub hdv (dvd_mul_of_dvd_left hdf _)
        exact dvd_add (dvd_mul_of_dvd_left hdf _) hr
    exact hiff _ _ hmod_eq
  set S := (vecToPoly f).roots.toFinset
  have hg_rp : IsRootPoly S (vecToPoly g) := isRootPoly_of_gcd_frob hcard hf_ne hg_dvd
  have hS_le : S.card < M := by
    rw [← hg_rp.2.1]; exact vecToPoly_natDegree_lt g (by omega)
  let init : Fin M → Option (Fin M → F) := fun i =>
    if i.val = 0 ∧ 2 ≤ polyLen (RingOps.ofField F) g then some g else none
  have hinv0 : CZInv h M t rs S 0 init := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i p hp; dsimp only [init] at hp
      by_cases hc : i.val = 0 ∧ 2 ≤ polyLen (RingOps.ofField F) g
      · rw [ite_eq_left hc, Option.some.injEq] at hp; subst hp
        have hpos : 0 < S.card := by
          rw [← hg_rp.2.1]; have := (polyLen_ge_two_iff g).mp hc.2; omega
        exact ⟨S, Finset.card_pos.mp hpos, hg_rp⟩
      · rw [ite_eq_right hc] at hp; cases hp
    · intro i p hp a ha; dsimp only [init] at hp
      by_cases hc : i.val = 0 ∧ 2 ≤ polyLen (RingOps.ofField F) g
      · rw [ite_eq_left hc, Option.some.injEq] at hp; subst hp
        rw [Multiset.mem_toFinset, mem_roots hg_rp.1, ← dvd_iff_isRoot, ← hg_rp.2.2] at ha; exact ha
      · rw [ite_eq_right hc] at hp; cases hp
    · intro a ha
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
      have hg2 : 2 ≤ polyLen (RingOps.ofField F) g := (polyLen_ge_two_iff g).mpr (hg_rp.2.1.symm ▸ hpos)
      refine ⟨⟨0, by omega⟩, ⟨g, by simp [init, hg2], (hg_rp.2.2 a).mp ha⟩, fun i ⟨p, hp, _⟩ => ?_⟩
      dsimp only [init] at hp; by_cases hi : i.val = 0
      · exact Fin.ext hi
      · rw [ite_eq_right (fun h => hi h.1)] at hp; cases hp
    · intro _ _ _ _ _ _ _ j hj; omega
  have hinv_step : ∀ k (st : Fin M → Option (Fin M → F)), CZInv h M t rs S k st →
      ∀ (hk : k < t), CZInv h M t rs S (k + 1) (czRound (RingOps.ofField F) h (rs ⟨k, hk⟩) st) := by
    intro k st ⟨hbuck, hsub, huniq, hsep⟩ hk
    set r := rs ⟨k, hk⟩
    let cands : Fin (2 * M) → Option (Fin M → F) := fun idx =>
      match st ⟨idx.val / 2, by omega⟩ with
      | none => none
      | some q =>
        let tr := polyTrace (RingOps.ofField F) h q r
        let rhs := if idx.val % 2 = 0 then tr else polyAdd (RingOps.ofField F) tr (polyOne (RingOps.ofField F) M)
        let part := polyGcd (RingOps.ofField F) q rhs
        if 2 ≤ polyLen (RingOps.ofField F) part then some part else none
    have hcand_rp : ∀ idx : Fin (2 * M), ∀ p, cands idx = some p →
        ∃ q B, st ⟨idx.val / 2, by omega⟩ = some q ∧ IsRootPoly B (vecToPoly q) ∧
          IsRootPoly (B.filter fun a => if idx.val % 2 = 0
            then (∑ e ∈ Finset.range h, (r * a) ^ (2 ^ e)) = 0
            else (∑ e ∈ Finset.range h, (r * a) ^ (2 ^ e)) ≠ 0) (vecToPoly p) ∧
          1 ≤ (vecToPoly p).natDegree := by
      intro idx p hp; dsimp only [cands] at hp
      cases hsq : st ⟨idx.val / 2, by omega⟩ with
      | none => rw [hsq] at hp; cases hp
      | some q =>
        rw [hsq] at hp; dsimp only at hp
        obtain ⟨B, _, hBq⟩ := hbuck _ q hsq
        have htr := polyTrace_spec h q r hM hBq.1
        obtain ⟨hr0, hr1⟩ := isRootPoly_split hcard hBq (fun _ => trivial) r htr
          (polyGcd_dvd_iff q (polyTrace (RingOps.ofField F) h q r) q)
          (fun d => by rw [polyGcd_dvd_iff q (polyAdd (RingOps.ofField F) (polyTrace (RingOps.ofField F) h q r) (polyOne (RingOps.ofField F) M)) q d,
            vecToPoly_add, vecToPoly_one (by omega)])
        by_cases hev : idx.val % 2 = 0
        · rw [ite_eq_left hev] at hp
          by_cases h2 : 2 ≤ polyLen (RingOps.ofField F) (polyGcd (RingOps.ofField F) q (polyTrace (RingOps.ofField F) h q r))
          · rw [ite_eq_left h2, Option.some.injEq] at hp; subst hp
            exact ⟨q, B, rfl, hBq, by simpa [hev] using hr0, (polyLen_ge_two_iff _).mp h2⟩
          · rw [ite_eq_right h2] at hp; cases hp
        · rw [ite_eq_right hev] at hp
          by_cases h2 : 2 ≤ polyLen (RingOps.ofField F) (polyGcd (RingOps.ofField F) q (polyAdd (RingOps.ofField F) (polyTrace (RingOps.ofField F) h q r) (polyOne (RingOps.ofField F) M)))
          · rw [ite_eq_left h2, Option.some.injEq] at hp; subst hp
            exact ⟨q, B, rfl, hBq, by simpa [hev] using hr1, (polyLen_ge_two_iff _).mp h2⟩
          · rw [ite_eq_right h2] at hp; cases hp
    have hcand_cov : ∀ a ∈ S, ∃! idx : Fin (2 * M), ∃ p, cands idx = some p ∧ (X - C a) ∣ vecToPoly p := by
      intro a ha
      obtain ⟨i, ⟨q, hsq, hqa⟩, hi_uniq⟩ := huniq a ha
      obtain ⟨B, _, hBq⟩ := hbuck i q hsq
      have haB : a ∈ B := (hBq.2.2 a).mpr hqa
      have htr := polyTrace_spec h q r hM hBq.1
      obtain ⟨hr0, hr1⟩ := isRootPoly_split hcard hBq (fun _ => trivial) r htr
        (polyGcd_dvd_iff q (polyTrace (RingOps.ofField F) h q r) q)
        (fun d => by rw [polyGcd_dvd_iff q (polyAdd (RingOps.ofField F) (polyTrace (RingOps.ofField F) h q r) (polyOne (RingOps.ofField F) M)) q d,
          vecToPoly_add, vecToPoly_one (by omega)])
      by_cases hta : (∑ e ∈ Finset.range h, (r * a) ^ (2 ^ e)) = 0
      · let idx0 : Fin (2 * M) := ⟨2 * i.val, by omega⟩
        have hdiv : 2 * i.val / 2 = i.val := by omega
        have hmod : 2 * i.val % 2 = 0 := by omega
        have haB0 : a ∈ B.filter fun x => (∑ e ∈ Finset.range h, (r * x) ^ (2 ^ e)) = 0 :=
          Finset.mem_filter.mpr ⟨haB, hta⟩
        have h2 : 2 ≤ polyLen (RingOps.ofField F) (polyGcd (RingOps.ofField F) q (polyTrace (RingOps.ofField F) h q r)) :=
          (polyLen_ge_two_iff _).mpr (hr0.2.1.symm ▸ Finset.card_pos.mpr ⟨a, haB0⟩)
        refine ⟨idx0, ⟨_, ?_, (hr0.2.2 a).mp haB0⟩, fun idx ⟨p, hp, hpa⟩ => ?_⟩
        · dsimp only [cands, idx0]
          have hfin : (⟨2 * i.val / 2, by omega⟩ : Fin M) = i := Fin.ext hdiv
          rw [hfin, hsq]; dsimp only; rw [ite_eq_left hmod, ite_eq_left h2]
        · obtain ⟨q', B', hsq', hBq', hBp, _⟩ := hcand_rp idx p hp
          have ha' := Finset.mem_filter.mp ((hBp.2.2 a).mpr hpa)
          have hid : (⟨idx.val / 2, by omega⟩ : Fin M) = i := hi_uniq _ ⟨q', hsq', (hBq'.2.2 a).mp ha'.1⟩
          have hm0 : idx.val % 2 = 0 := by
            by_contra hm1; have := ha'.2; rw [ite_eq_right hm1] at this; exact this hta
          exact Fin.ext (by have := congrArg Fin.val hid; dsimp only at this; dsimp only [idx0]; omega)
      · let idx1 : Fin (2 * M) := ⟨2 * i.val + 1, by omega⟩
        have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
        have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
        have haB1 : a ∈ B.filter fun x => (∑ e ∈ Finset.range h, (r * x) ^ (2 ^ e)) ≠ 0 :=
          Finset.mem_filter.mpr ⟨haB, hta⟩
        have h2 : 2 ≤ polyLen (RingOps.ofField F) (polyGcd (RingOps.ofField F) q (polyAdd (RingOps.ofField F) (polyTrace (RingOps.ofField F) h q r) (polyOne (RingOps.ofField F) M))) :=
          (polyLen_ge_two_iff _).mpr (hr1.2.1.symm ▸ Finset.card_pos.mpr ⟨a, haB1⟩)
        refine ⟨idx1, ⟨_, ?_, (hr1.2.2 a).mp haB1⟩, fun idx ⟨p, hp, hpa⟩ => ?_⟩
        · dsimp only [cands, idx1]
          have hfin : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin M) = i := Fin.ext hdiv
          rw [hfin, hsq]; dsimp only; rw [ite_eq_right hmod, ite_eq_left h2]
        · obtain ⟨q', B', hsq', hBq', hBp, _⟩ := hcand_rp idx p hp
          have ha' := Finset.mem_filter.mp ((hBp.2.2 a).mpr hpa)
          have hid : (⟨idx.val / 2, by omega⟩ : Fin M) = i := hi_uniq _ ⟨q', hsq', (hBq'.2.2 a).mp ha'.1⟩
          have hm1 : idx.val % 2 ≠ 0 := by
            intro hm0; have := ha'.2; rw [ite_eq_left hm0] at this; exact hta this
          exact Fin.ext (by have := congrArg Fin.val hid; dsimp only at this; dsimp only [idx1]; omega)
    have hfit : ((List.ofFn cands).filterMap id).length ≤ M := by
      have aux : ∀ (n : Nat) (f : Fin n → Option (Fin M → F)),
          ((List.ofFn f).filterMap id).length = (Finset.univ.filter fun i : Fin n => (f i).isSome).card := by
        intro n; induction n with
        | zero => intro f; simp
        | succ n ihn =>
          intro f; rw [List.ofFn_succ, List.filterMap_cons, Fin.card_filter_univ_succ]
          have hih := ihn (fun i => f i.succ)
          cases h0 : f 0
          · simp only [id_eq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            exact hih
          · simp only [id_eq, Option.isSome_some, ↓reduceIte, List.length_cons]
            exact congrArg (· + 1) hih
      rw [aux (2 * M) cands]
      let A := Finset.univ.filter fun idx : Fin (2 * M) => (cands idx).isSome
      have hle_S : A.card ≤ S.card := by
        have hpick : ∀ idx : A, ∃ a : S, ∃ p, cands idx.1 = some p ∧ (X - C a.1) ∣ vecToPoly p := by
          intro ⟨idx, hidx⟩
          rw [Finset.mem_filter] at hidx
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hidx.2
          obtain ⟨q, B, hsq, hBq, hBp, hdeg⟩ := hcand_rp idx p hp
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (hBp.2.1 ▸ hdeg)
          have haB := (Finset.mem_filter.mp ha).1
          have haS : a ∈ S := hsub _ q hsq a (Multiset.mem_toFinset.mpr ((mem_roots hBq.1).mpr
            (dvd_iff_isRoot.mp ((hBq.2.2 a).mp haB))))
          exact ⟨⟨a, haS⟩, p, hp, (hBp.2.2 a).mp ha⟩
        choose pick hpick using hpick
        have hinj : Function.Injective pick := fun x y he => by
          obtain ⟨px, hpx, hdx⟩ := hpick x
          obtain ⟨py, hpy, hdy⟩ := hpick y
          rw [← he] at hdy
          obtain ⟨_, _, hu⟩ := hcand_cov (pick x).1 (pick x).2
          exact Subtype.ext ((hu x.1 ⟨px, hpx, hdx⟩).trans (hu y.1 ⟨py, hpy, hdy⟩).symm)
        simpa using Fintype.card_le_of_injective pick hinj
      exact hle_S.trans hS_le.le
    have hcomp_eq : ∀ p : Fin M → F,
        (∃ i : Fin M, compactOpt M cands i = some p) ↔ ∃ idx : Fin (2 * M), cands idx = some p := by
      intro p
      have hlist := compactOpt_toList_eq cands hfit
      have hmem {n : Nat} (xs : Fin n → Option (Fin M → F)) :
          (∃ i, xs i = some p) ↔ p ∈ (List.ofFn xs).filterMap id := by
        simp only [List.mem_filterMap, List.mem_ofFn, id_eq, exists_exists_eq_and]
      rw [hmem, hmem, hlist]
    change CZInv h M t rs S (k + 1) (compactOpt M cands)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i p hp
      obtain ⟨idx, hidx⟩ := compactOpt_mem_of_some hp
      obtain ⟨_, _, _, _, hBp, hdeg⟩ := hcand_rp idx p hidx
      exact ⟨_, Finset.card_pos.mp (hBp.2.1 ▸ hdeg), hBp⟩
    · intro i p hp a ha
      obtain ⟨idx, hidx⟩ := compactOpt_mem_of_some hp
      obtain ⟨q, B, hsq, hBq, hBp, _⟩ := hcand_rp idx p hidx
      have ha' := (Finset.mem_filter.mp ((hBp.2.2 a).mpr (dvd_iff_isRoot.mpr
        ((mem_roots hBp.1).mp (Multiset.mem_toFinset.mp ha))))).1
      exact hsub _ q hsq a (Multiset.mem_toFinset.mpr ((mem_roots hBq.1).mpr
        (dvd_iff_isRoot.mp ((hBq.2.2 a).mp ha'))))
    · intro a ha
      obtain ⟨idx, ⟨p, hidx, hpa⟩, hidx_u⟩ := hcand_cov a ha
      obtain ⟨i, hi⟩ := (hcomp_eq p).mpr ⟨idx, hidx⟩
      refine ⟨i, ⟨p, hi, hpa⟩, fun i' ⟨p', hi', hpa'⟩ => ?_⟩
      obtain ⟨idx', hidx'⟩ := compactOpt_mem_of_some hi'
      have heq_idx : idx' = idx := hidx_u idx' ⟨p', hidx', hpa'⟩
      have heq_p : p' = p := Option.some.inj (by rw [← hidx', heq_idx, hidx])
      subst heq_p
      have hnd : ((List.ofFn cands).filterMap id).Nodup := by
        refine nodup_filterMap_of_inj fun u v q hu hv => ?_
        obtain ⟨_, B, hsq, hBq0, hBq, hdeg⟩ := hcand_rp u q hu
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (hBq.2.1 ▸ hdeg)
        have hbS : b ∈ S := hsub _ _ hsq b (Multiset.mem_toFinset.mpr ((mem_roots hBq0.1).mpr
          (dvd_iff_isRoot.mp ((hBq0.2.2 b).mp (Finset.mem_filter.mp hb).1))))
        obtain ⟨_, _, hbu⟩ := hcand_cov b hbS
        exact (hbu v ⟨q, hv, (hBq.2.2 b).mp hb⟩).trans (hbu u ⟨q, hu, (hBq.2.2 b).mp hb⟩).symm |>.symm
      unfold compactOpt at hi hi'
      obtain ⟨hli, hgi⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨hli', hgi'⟩ := List.getElem?_eq_some_iff.mp hi'
      exact Fin.ext (hnd.getElem_inj_iff.mp (hgi'.trans hgi.symm))
    · intro i p hp a b ha hb j hj
      obtain ⟨idx, hidx⟩ := compactOpt_mem_of_some hp
      obtain ⟨q, B, hsq, hBq, hBp, _⟩ := hcand_rp idx p hidx
      have ha' := Finset.mem_filter.mp ((hBp.2.2 a).mpr ha)
      have hb' := Finset.mem_filter.mp ((hBp.2.2 b).mpr hb)
      by_cases hjk : j.val < k
      · exact hsep _ q hsq a b ((hBq.2.2 a).mp ha'.1) ((hBq.2.2 b).mp hb'.1) j hjk
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        rw [hjeq, mul_sub, CharTwo.sub_eq_add, trace_add]
        have ha2 := ha'.2; have hb2 := hb'.2
        by_cases hev : idx.val % 2 = 0
        · rw [ite_eq_left hev] at ha2 hb2; simp [r, ha2, hb2]
        · rw [ite_eq_right hev] at ha2 hb2
          have hta1 : (∑ e ∈ Finset.range h, (r * a) ^ (2 ^ e)) = 1 :=
            (trace_eval_zero_or_one hcard _).resolve_left ha2
          have htb1 : (∑ e ∈ Finset.range h, (r * b) ^ (2 ^ e)) = 1 :=
            (trace_eval_zero_or_one hcard _).resolve_left hb2
          simp [r, hta1, htb1, CharTwo.add_self_eq_zero]
  have hinv_all : ∀ k, k ≤ t → CZInv h M t rs S k (czIter (RingOps.ofField F) h rs init k) := by
    intro k; induction k with
    | zero => intro _; exact hinv0
    | succ k ih =>
      intro hk; rw [czIter, dite_eq_left (by omega)]
      exact hinv_step k _ (ih (by omega)) (by omega)
  obtain ⟨hbuck, hsub, huniq, hsep⟩ := hinv_all t le_rfl
  have hout_def : ∀ i : Fin M, czRoots (RingOps.ofField F) h rs f i =
      match czIter (RingOps.ofField F) h rs init t i with
      | none => none
      | some p =>
        if polyLen (RingOps.ofField F) p = 2 then
          some (-(p ⟨0, by omega⟩ * (p ⟨1, hM⟩)⁻¹))
        else none := by
    intro i; unfold czRoots; rw [ite_eq_right (show ¬ polyLen (RingOps.ofField F) f ≤ 1 by omega)]
    dsimp only
    change (match czIter (RingOps.ofField F) h rs init t i with | none => none | some p => _) = _
    cases czIter (RingOps.ofField F) h rs init t i with
    | none => rfl
    | some p =>
      dsimp only
      by_cases hdeg : polyLen (RingOps.ofField F) p = 2
      · rw [dite_eq_left hdeg, ite_eq_left hdeg]
        change some (0 - p ⟨0, by omega⟩ * (p ⟨1, hM⟩)⁻¹) = _
        rw [zero_sub]
      · rw [dite_eq_right hdeg, ite_eq_right hdeg]
  have hmem_some (i : Fin M) (a : F) (hcz : czRoots (RingOps.ofField F) h rs f i = some a) :
      ∃ p, czIter (RingOps.ofField F) h rs init t i = some p ∧ (X - C a) ∣ vecToPoly p := by
    rw [hout_def] at hcz
    cases hst : czIter (RingOps.ofField F) h rs init t i with
    | none => rw [hst] at hcz; cases hcz
    | some p =>
      rw [hst] at hcz; dsimp only at hcz
      by_cases hdeg : polyLen (RingOps.ofField F) p = 2
      · rw [ite_eq_left hdeg, Option.some.injEq] at hcz
        obtain ⟨B, _, hBp⟩ := hbuck i p hst
        have hB1 : B.card = 1 := by
          have := (polyLen_eq_succ_natDegree p hBp.1).symm.trans hdeg
          have hBc := hBp.2.1
          omega
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
        have hba := isRootPoly_root_of_card_one hBp p rfl (by omega) hM
        rw [hcz] at hba; subst hba
        exact ⟨p, rfl, (hBp.2.2 a).mp (Finset.mem_singleton_self a)⟩
      · rw [ite_eq_right hdeg] at hcz; cases hcz
  refine ⟨?_, ?_, ?_⟩
  · intro i a hi
    obtain ⟨p, hst, hd⟩ := hmem_some i a hi
    obtain ⟨_, _, hBp⟩ := hbuck i p hst
    exact hsub i p hst a (Multiset.mem_toFinset.mpr ((mem_roots hBp.1).mpr (dvd_iff_isRoot.mp hd)))
  · intro i j a hi hj
    obtain ⟨pi, hsi, hdi⟩ := hmem_some i a hi
    obtain ⟨pj, hsj, hdj⟩ := hmem_some j a hj
    obtain ⟨_, _, hBp⟩ := hbuck i pi hsi
    have haS := hsub i pi hsi a (Multiset.mem_toFinset.mpr ((mem_roots hBp.1).mpr (dvd_iff_isRoot.mp hdi)))
    obtain ⟨_, _, hu⟩ := huniq a haS
    exact (hu i ⟨pi, hsi, hdi⟩).trans (hu j ⟨pj, hsj, hdj⟩).symm
  · intro hS_sep a ha
    obtain ⟨i, ⟨p, hst, hda⟩, _⟩ := huniq a ha
    obtain ⟨B, _, hBp⟩ := hbuck i p hst
    have hB_eq : B = {a} := by
      ext b; simp only [Finset.mem_singleton]
      constructor
      · intro hb; by_contra hne
        have hbS := hsub i p hst b (Multiset.mem_toFinset.mpr ((mem_roots hBp.1).mpr
          (dvd_iff_isRoot.mp ((hBp.2.2 b).mp hb))))
        obtain ⟨j, hj⟩ := hS_sep a ha b hbS (Ne.symm hne)
        exact hj (hsep i p hst a b hda ((hBp.2.2 b).mp hb) j j.isLt)
      · rintro rfl; exact (hBp.2.2 b).mpr hda
    subst hB_eq
    have hdeg2 : polyLen (RingOps.ofField F) p = 2 := by
      rw [polyLen_eq_succ_natDegree p hBp.1, hBp.2.1]; simp
    refine ⟨i, ?_⟩
    rw [hout_def, hst]; dsimp only; rw [ite_eq_left hdeg2, Option.some.injEq]
    exact isRootPoly_root_of_card_one hBp p rfl (by omega) hM

/-- Full specification of `czRoots` over `𝔽_{2^h}`:
every returned element is a root of `f`, returned elements are pairwise distinct,
and whenever `rs` separates all distinct pairs of roots of `f`, every root is returned. -/
theorem czRoots_spec [CharP F 2] {h M t : Nat} (hh : 0 < h)
    (hcard : Fintype.card F = 2 ^ h) (rs : Fin t → F) (f : Fin M → F)
    (hf : vecToPoly f ≠ 0) :
    let S := (vecToPoly f).roots.toFinset
    let out := czRoots (RingOps.ofField F) h rs f
    (∀ i a, out i = some a → a ∈ S) ∧
    (∀ i j a, out i = some a → out j = some a → i = j) ∧
    (SeparatesAll h rs S → ∀ a ∈ S, ∃ i, out i = some a) := by
  by_cases h2 : 2 ≤ polyLen (RingOps.ofField F) f
  · exact czRoots_spec_aux hh hcard rs f h2
  · have hle : polyLen (RingOps.ofField F) f ≤ 1 := by omega
    have hnone : ∀ i, czRoots (RingOps.ofField F) h rs f i = none := fun i => by
      unfold czRoots; rw [ite_eq_left hle]
    have hdeg0 : (vecToPoly f).natDegree = 0 := by
      have := polyLen_eq_succ_natDegree f hf; omega
    refine ⟨fun i a h => (by rw [hnone] at h; cases h),
      fun i _ _ h _ => (by rw [hnone] at h; cases h),
      fun _ a ha => ?_⟩
    exfalso
    have h1 : 1 ≤ (vecToPoly f).roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨a, Multiset.mem_toFinset.mp ha⟩
    have h2 := card_roots' (vecToPoly f)
    omega

end CZRoots

end NPOracle.WeakList
