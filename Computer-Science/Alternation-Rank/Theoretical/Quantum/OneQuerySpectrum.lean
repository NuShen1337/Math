import Theoretical.Quantum.TwistedSpectrumMass
import Mathlib.Algebra.Field.GeomSum

open scoped BigOperators ComplexConjugate

namespace NPOracle.PhaseGram

variable {a : Nat}

private theorem spectrum_shift (m : Nat) (w : Fin (a + 1) → Bool) (j : Fin (a + 1)) :
    wordSpectrum m (twistedShift m w) j = wordSpectrum m w j := by
  have hGram : (fun i k => (wordProduct (twistedShift m w) i k : ℂ)) =
      twistedConjugate m (fun i k => (wordProduct w i k : ℂ)) := by
    funext i k
    simp [twisted_shift_word_product, twistedConjugate, Complex.ofReal_mul]
  apply Complex.ofReal_injective
  rw [← fourier_entry_word, hGram, fourier_diagonal_conjugate, fourier_entry_word]

private theorem spectrum_negate (m : Nat) (w : Fin (a + 1) → Bool) (j : Fin (a + 1)) :
    wordSpectrum m (fun i => !w i) j = wordSpectrum m w j := by
  have hGram : (fun i k => (wordProduct (fun l => !w l) i k : ℂ)) =
      fun i k => (wordProduct w i k : ℂ) := by
    funext i k
    cases hi : w i <;> cases hk : w k <;> simp [wordProduct, sign, hi, hk]
  apply Complex.ofReal_injective
  rw [← fourier_entry_word, hGram, fourier_entry_word]

private theorem rotate_constant (t : Nat) (ht : t ≤ a + 1) (i : Fin (a + 1)) :
    ((twistedShift 1)^[t] (fun (_ : Fin (a + 1)) => false)) i = decide (i.val < t) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', twistedShift, ih (by omega)]
    refine Fin.cases ?_ (fun j => ?_) i
    · have hprev : previous a 0 = Fin.last a :=
        (Equiv.symm_apply_eq _).2 (finRotate_last (n := a)).symm
      rw [hprev]
      have hn : ¬a < t := by omega
      simp [boundaryTwist, hn]
    · have hprev : previous a j.succ = j.castSucc :=
        (Equiv.symm_apply_eq _).2 (finRotate_of_lt j.isLt).symm
      rw [hprev]
      simp [boundaryTwist]

private theorem rotate_constant_spectrum (t : Nat) (j : Fin (a + 1)) :
    wordSpectrum 1 ((twistedShift 1)^[t] (fun _ => false)) j = wordSpectrum 1 (fun _ => false) j := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', spectrum_shift, ih]

/-- Every one-query legal word has the spectrum of the constant word under
the antiperiodic Fourier transform. -/
theorem one_query_spectrum_singleton (w : LegalWord a 1) (j : Fin (a + 1)) :
    wordSpectrum 1 w.val j = wordSpectrum 1 (fun _ => false) j := by
  obtain ⟨cuts, hlen, hw⟩ := w.property
  rw [← hw]
  cases cuts with
  | nil => rfl
  | cons cut rest =>
    have hlen' : rest.length = 0 := by simpa using hlen
    rw [List.length_eq_zero_iff.mp hlen']
    have thisWord : batchPhaseWord [cut] = thresholdPhase cut := by
      funext i
      simp [batchPhaseWord]
    rw [thisWord]
    cases hactive : cut.2
    · have he : thresholdPhase cut = fun _ => false := by
        funext i
        simp [thresholdPhase, hactive]
      rw [he]
    · let t := cut.1.val
      have ht : t ≤ a + 1 := Nat.le_of_lt_succ cut.1.isLt
      have he : thresholdPhase cut =
          fun i => !(((twistedShift 1)^[t] (fun _ => false)) i) := by
        funext i
        rw [rotate_constant t ht]
        by_cases hle : cut.1.val ≤ i.val
        · have hlt : ¬i.val < cut.1.val := by omega
          simp [thresholdPhase, hactive, t, hle, hlt]
        · have hlt : i.val < cut.1.val := by omega
          simp [thresholdPhase, hactive, t, hle, hlt]
      rw [he, spectrum_negate, rotate_constant_spectrum]

theorem one_query_convex_spectrum_singleton (p : LegalWord a 1 → ℝ) (h : ∑ w, p w = 1) (j : Fin (a + 1)) :
    (∑ w, p w * wordSpectrum 1 w.val j) = wordSpectrum 1 (fun _ => false) j := by
  simp only [one_query_spectrum_singleton, ← Finset.sum_mul, h, one_mul]

private theorem one_root_conj_pow (j : Fin (a + 1)) :
    conj (twistedRoot 1 j) ^ (a + 1) = -1 := by
  rw [← map_pow, twisted_root_pow_length]
  norm_num [sign]

private theorem one_root_conj_ne_one (j : Fin (a + 1)) : conj (twistedRoot 1 j) ≠ 1 := by
  intro h
  have hpow := one_root_conj_pow j
  rw [h, one_pow] at hpow
  norm_num at hpow

private theorem one_query_spectrum_norm (j : Fin (a + 1)) :
    wordSpectrum 1 (fun _ => false) j =
      4 / ((a + 1 : ℝ) * ‖1 - conj (twistedRoot 1 j)‖ ^ 2) := by
  let q := conj (twistedRoot 1 j)
  have hq : q ≠ 1 := one_root_conj_ne_one j
  have hs : (∑ k : Fin (a + 1), q ^ k.val) = (2 : ℂ) / (1 - q) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => q ^ k), geom_sum_eq hq, one_root_conj_pow]
    have hden : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    field_simp
    ring
  unfold wordSpectrum
  simp only [sign, Bool.false_eq_true, ite_false, Complex.ofReal_one, mul_one, twistedTone, map_pow]
  change ‖∑ k : Fin (a + 1), q ^ k.val‖ ^ 2 / (a + 1) = _
  rw [hs, norm_div, Complex.norm_ofNat, div_pow, div_div]
  ring

private theorem one_root_conj_angle (j : Fin (a + 1)) :
    conj (twistedRoot 1 j) = Complex.exp (Complex.I * (-(twistedAngle 1 j) : ℝ)) := by
  rw [twistedRoot, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg]
  rw [mul_comm ((twistedAngle 1 j : ℂ))]

private theorem one_root_half_sin (j : Fin (a + 1)) :
    ‖1 - conj (twistedRoot 1 j)‖ = 2 * |Real.sin (twistedAngle 1 j / 2)| := by
  rw [one_root_conj_angle, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
    neg_div, Real.sin_neg, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem one_query_spectrum_closed (j : Fin (a + 1)) :
    wordSpectrum 1 (fun _ => false) j = 1 / ((a + 1 : ℝ) * Real.sin (twistedAngle 1 j / 2) ^ 2) := by
  have hn : ‖1 - conj (twistedRoot 1 j)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((one_root_conj_ne_one j).symm))
  have hs : Real.sin (twistedAngle 1 j / 2) ≠ 0 := fun h =>
    hn (by rw [one_root_half_sin, h, abs_zero, mul_zero])
  rw [one_query_spectrum_norm, one_root_half_sin, mul_pow, sq_abs]
  field_simp
  ring

private theorem one_root_pair_distances (j : Fin (a + 1)) (heven : (a + 1) % 2 = 0) :
    ‖1 - conj (twistedRoot 1 j)‖ * ‖1 - conj (twistedRoot 1 (oppositeFrequency j))‖ =
      2 * |Real.sin (twistedAngle 1 j)| := by
  rw [opposite_root 1 j heven, map_neg, sub_neg_eq_add, ← norm_mul]
  rw [show (1 - conj (twistedRoot 1 j)) * (1 + conj (twistedRoot 1 j)) =
    1 - conj (twistedRoot 1 j) ^ 2 by ring]
  rw [one_root_conj_angle, ← Complex.exp_nat_mul]
  have he : 2 * (Complex.I * ((-(twistedAngle 1 j) : ℝ) : ℂ)) =
      Complex.I * ((-(2 * twistedAngle 1 j) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [show ((2 : ℕ) : ℂ) = (2 : ℂ) from rfl, he, norm_sub_rev,
    Complex.norm_exp_I_mul_ofReal_sub_one,
    show -(2 * twistedAngle 1 j) / 2 = -(twistedAngle 1 j) by ring,
    Real.sin_neg, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem one_query_pair_coefficient (j : Fin (a + 1)) (heven : (a + 1) % 2 = 0) :
    Real.sqrt (wordSpectrum 1 (fun _ => false) j * wordSpectrum 1 (fun _ => false) (oppositeFrequency j)) =
      2 / ((a + 1 : ℝ) * |Real.sin (twistedAngle 1 j)|) := by
  let u := ‖1 - conj (twistedRoot 1 j)‖
  let v := ‖1 - conj (twistedRoot 1 (oppositeFrequency j))‖
  have hu : 0 < u := norm_pos_iff.mpr (sub_ne_zero.mpr (one_root_conj_ne_one j).symm)
  have hv : 0 < v := norm_pos_iff.mpr (sub_ne_zero.mpr (one_root_conj_ne_one _).symm)
  have hd : u * v = 2 * |Real.sin (twistedAngle 1 j)| := one_root_pair_distances j heven
  have hs : 0 < |Real.sin (twistedAngle 1 j)| := by
    have h := mul_pos hu hv
    rw [hd] at h
    linarith only [h]
  have hn : (0 : ℝ) < ↑a + 1 := by positivity
  calc
    _ = 4 / ((a + 1 : ℝ) * (u * v)) := by
      rw [one_query_spectrum_norm, one_query_spectrum_norm]
      change Real.sqrt (4 / ((a + 1 : ℝ) * u ^ 2) * (4 / ((a + 1 : ℝ) * v ^ 2))) =
        4 / ((a + 1 : ℝ) * (u * v))
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2
      field_simp
    _ = _ := by
      rw [hd]
      field_simp
      ring

theorem one_query_angle (j : Fin (a + 1)) :
    twistedAngle 1 j = (2 * j.val + 1 : ℝ) * Real.pi / (a + 1) := by
  unfold twistedAngle
  norm_num
  ring

/-- The paired-spectrum advantage for one query is the source's cosecant sum
scaled by the square of the number of ranks. -/
theorem one_query_cosecant_gain (heven : (a + 1) % 2 = 0) :
    (1 / (2 * (a + 1)) : ℝ) * ∑ j : Fin (a + 1),
      Real.sqrt (wordSpectrum 1 (fun _ => false) j * wordSpectrum 1 (fun _ => false) (oppositeFrequency j)) =
    (1 / (a + 1) ^ 2 : ℝ) * ∑ j : Fin (a + 1), |Real.sin ((2 * j.val + 1 : ℝ) * Real.pi / (a + 1))|⁻¹ := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_query_pair_coefficient j heven, ← one_query_angle]
  have hn : (↑a + 1 : ℝ) ≠ 0 := by positivity
  field_simp

end NPOracle.PhaseGram
