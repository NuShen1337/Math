import Theoretical.Quantum.TwistedPhaseFourier
import Theoretical.Quantum.TwistedSpectrumMassModel

open scoped BigOperators ComplexConjugate

namespace NPOracle.PhaseGram

variable {a : Nat}

private def signVector (w : Fin (a + 1) → Bool) : EuclideanSpace ℂ (Fin (a + 1)) :=
  WithLp.toLp 2 fun i => (sign (w i) : ℂ)

private theorem spectrum_inner (m : Nat) (j : Fin (a + 1)) (w : Fin (a + 1) → Bool) :
    wordSpectrum m w j = ‖inner ℂ (fourierVector m j) (signVector w)‖ ^ 2 := by
  let c : ℝ := (Real.sqrt (a + 1))⁻¹
  let term (i : Fin (a + 1)) := conj (twistedTone m j i) * (sign (w i) : ℂ)
  have hi : inner ℂ (fourierVector m j) (signVector w) = (c : ℂ) * ∑ i, term i := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply]
    change (sign (w i) : ℂ) * conj ((c : ℂ) * twistedTone m j i) = _
    rw [map_mul, Complex.conj_ofReal]
    dsimp [term]
    ring
  rw [hi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by dsimp [c]; positivity)]
  change ‖∑ i, term i‖ ^ 2 / (a + 1) = ((Real.sqrt (a + 1))⁻¹) ^ 2 * ‖∑ i, term i‖ ^ 2
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  ring

theorem word_spectrum_nonneg (m : Nat) (w : Fin (a + 1) → Bool) (j : Fin (a + 1)) :
    0 ≤ wordSpectrum m w j := by unfold wordSpectrum; positivity

/-- Every legal-word spectrum has trace equal to the number of ranks. -/
theorem word_spectrum_total (m : Nat) (w : Fin (a + 1) → Bool) :
    ∑ j, wordSpectrum m w j = (a + 1 : ℝ) := by
  obtain ⟨basis, hb⟩ := exists_fourier_basis (a := a) m
  calc
    _ = ∑ j, ‖basis.repr (signVector w) j‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [OrthonormalBasis.repr_apply_apply, hb, spectrum_inner]
    _ = ‖basis.repr (signVector w)‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
    _ = ‖signVector w‖ ^ 2 := by rw [basis.repr.norm_map]
    _ = _ := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsign (i : Fin (a + 1)) : ‖signVector w i‖ ^ 2 = 1 := by
        change ‖(sign (w i) : ℂ)‖ ^ 2 = 1
        cases w i <;> simp [sign]
      simp [hsign]

theorem convex_spectrum_normalized (m : Nat) (p : LegalWord a m → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hmass : ∑ w, p w = 1) :
    (∀ j, 0 ≤ ∑ w : LegalWord a m, p w * wordSpectrum m w.val j) ∧
    (∑ j, ∑ w : LegalWord a m, p w * wordSpectrum m w.val j) = (a + 1 : ℝ) := by
  constructor
  · exact fun j => Finset.sum_nonneg fun w _ => mul_nonneg (hp w) (word_spectrum_nonneg _ _ _)
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, word_spectrum_total, ← Finset.sum_mul, hmass, one_mul]

theorem opposite_frequency_involutive (heven : (a + 1) % 2 = 0) :
    Function.Involutive (oppositeFrequency : Fin (a + 1) → Fin (a + 1)) := by
  intro i
  apply Fin.ext
  change (((i.val + (a + 1) / 2) % (a + 1)) + (a + 1) / 2) % (a + 1) = i.val
  rw [Nat.mod_add_mod, Nat.add_assoc, show (a + 1) / 2 + (a + 1) / 2 = a + 1 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem angle_opposite (m : Nat) (j : Fin (a + 1)) (heven : (a + 1) % 2 = 0) :
    twistedAngle m (oppositeFrequency j) =
      if j.val + (a + 1) / 2 < a + 1 then twistedAngle m j + Real.pi else
        twistedAngle m j - Real.pi := by
  let n := a + 1
  let h := n / 2
  have hn : n = 2 * h := by dsimp [n, h]; omega
  have hn' : (↑a + 1 : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hn
  have hnℝ : (n : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hn
  have hj : j.val < n := j.isLt
  change (2 * Real.pi * ((j.val + h) % n : ℕ) + Real.pi * (m % 2 : ℕ)) / (↑a + 1 : ℝ) =
    if j.val + h < n then
      (2 * Real.pi * j.val + Real.pi * (m % 2 : ℕ)) / (↑a + 1 : ℝ) + Real.pi
    else (2 * Real.pi * j.val + Real.pi * (m % 2 : ℕ)) / (↑a + 1 : ℝ) - Real.pi
  by_cases hjh : j.val + h < n
  · rw [ite_eq_left hjh, Nat.mod_eq_of_lt hjh]
    push_cast
    field_simp
    rw [hn']
    ring
  · have hmod : (j.val + h) % n = j.val + h - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right hjh, hmod, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    rw [hn', hnℝ]
    ring

theorem opposite_root (m : Nat) (j : Fin (a + 1)) (heven : (a + 1) % 2 = 0) :
    twistedRoot m (oppositeFrequency j) = -(twistedRoot m j) := by
  have hm : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  unfold twistedRoot
  rw [angle_opposite m j heven]
  split
  · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one]
  · rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, ← neg_mul, hm, mul_neg, mul_one]

private theorem exponent_parity (i : Fin (a + 1)) :
    (-1 : ℂ) ^ i.val = (sign (parityLabel i) : ℂ) := by
  have hi := Nat.mod_add_div i.val 2
  conv_lhs =>
    rw [← hi, pow_add, pow_mul]
  have hpow : (-1 : ℂ) ^ 2 = 1 := by norm_num
  rw [hpow, one_pow, mul_one]
  by_cases h : i.val % 2 = 1
  · simp [parityLabel, sign, h]
  · have hz : i.val % 2 = 0 := by omega
    simp [parityLabel, sign, hz]

/-- At even length the parity multiplier exchanges frequencies separated by
half a cycle, in the normalized twisted Fourier basis. -/
theorem parity_fourier_pair (m : Nat) (j : Fin (a + 1)) (heven : (a + 1) % 2 = 0) :
    fourierVector m (oppositeFrequency j) =
      WithLp.toLp 2 (fun i => (sign (parityLabel i) : ℂ) * fourierVector m j i) := by
  apply PiLp.ext
  intro i
  change ((Real.sqrt (a + 1))⁻¹ : ℝ) * twistedRoot m (oppositeFrequency j) ^ i.val =
    (sign (parityLabel i) : ℂ) * (((Real.sqrt (a + 1))⁻¹ : ℝ) * twistedRoot m j ^ i.val)
  rw [opposite_root m j heven, neg_eq_neg_one_mul, mul_pow, exponent_parity]
  ring

end NPOracle.PhaseGram
