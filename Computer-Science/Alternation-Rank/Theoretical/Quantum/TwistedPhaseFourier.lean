import Theoretical.Quantum.TwistedPhaseGram
import Theoretical.Quantum.TwistedPhaseFourierModel

open scoped BigOperators ComplexConjugate

namespace NPOracle.PhaseGram

variable {a m : Nat}

theorem norm_twisted_root (m : Nat) (j : Fin (a + 1)) : ‖twistedRoot m j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem twisted_root_pow_length (m : Nat) (j : Fin (a + 1)) :
    twistedRoot m j ^ (a + 1) = (sign (decide (m % 2 = 1)) : ℂ) := by
  have hn : (↑a + 1 : ℝ) ≠ 0 := by positivity
  have ha : (↑((a + 1 : ℕ)) : ℂ) * ((twistedAngle m j : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ) * j.val) * Complex.I + ((Real.pi : ℂ) * (m % 2 : ℕ)) * Complex.I := by
    unfold twistedAngle
    push_cast
    have hn' : (↑a + 1 : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
  rw [twistedRoot, ← Complex.exp_nat_mul, ha, Complex.exp_add]
  have h₁ : Complex.exp ((2 * (Real.pi : ℂ) * j.val) * Complex.I) = 1 := by
    rw [show (2 * (Real.pi : ℂ) * j.val) * Complex.I =
      (j.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [h₁, one_mul]
  by_cases hm : m % 2 = 1
  · simp [hm, sign, Complex.exp_pi_mul_I]
  · have hz : m % 2 = 0 := by omega
    simp [hz, sign]

private theorem tone_next (m : Nat) (j k : Fin (a + 1)) :
    (sign (boundaryTwist m (finRotate (a + 1) k)) : ℂ) *
      twistedTone m j (finRotate (a + 1) k) = twistedRoot m j * twistedTone m j k := by
  by_cases h : k = Fin.last a
  · subst k
    rw [finRotate_last]
    simp only [boundaryTwist, twistedTone, Fin.val_zero, pow_zero, mul_one, Fin.val_last]
    rw [← pow_succ', twisted_root_pow_length]
    simp
  · have hzero : finRotate (a + 1) k ≠ 0 := by
      intro hz
      apply h
      exact (finRotate _).injective (hz.trans finRotate_last.symm)
    simp only [boundaryTwist, hzero, ite_false, sign, Bool.false_eq_true, Complex.ofReal_one, one_mul, twistedTone,
      coe_finRotate_of_ne_last h, pow_succ']

private theorem fourier_entry_apply (m : Nat) (j k : Fin (a + 1))
    (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    fourierEntry m j k G = (↑((a + 1 : ℕ)) : ℂ)⁻¹ *
      ∑ i, ∑ l, conj (twistedTone m j i) * G i l * twistedTone m k l := rfl

theorem fourier_entry_conjugate (m : Nat) (j k : Fin (a + 1)) (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    fourierEntry m j k (twistedConjugate m G) =
      (conj (twistedRoot m j) * twistedRoot m k) * fourierEntry m j k G := by
  let rot := finRotate (a + 1)
  let f (i l : Fin (a + 1)) :=
    conj (twistedTone m j i) * twistedConjugate m G i l * twistedTone m k l
  have hreindex : (∑ i, ∑ l, f i l) = ∑ i, ∑ l, f (rot i) (rot l) := by
    calc
      _ = ∑ i, ∑ l, f (rot i) l := (Equiv.sum_comp rot _).symm
      _ = _ := Finset.sum_congr rfl fun i _ => (Equiv.sum_comp rot (f (rot i))).symm
  have hp (i l : Fin (a + 1)) :
      f (rot i) (rot l) = (conj (twistedRoot m j) * twistedRoot m k) *
        (conj (twistedTone m j i) * G i l * twistedTone m k l) := by
    let s (u : Fin (a + 1)) : ℂ := ↑(sign (boundaryTwist m (rot u)))
    have hconj (u : Fin (a + 1)) : conj (s u) = s u := Complex.conj_ofReal _
    calc
      _ = conj (twistedTone m j (rot i)) * ((s i * s l) * G i l) * twistedTone m k (rot l) := by
        simp only [f, twistedConjugate, rot, previous, Equiv.symm_apply_apply, Complex.ofReal_mul, s]
      _ = conj (s i * twistedTone m j (rot i)) * G i l * (s l * twistedTone m k (rot l)) := by
        rw [map_mul, hconj]
        ring
      _ = _ := by
        have h₁ := tone_next m j i
        have h₂ := tone_next m k l
        change s i * twistedTone m j (rot i) = _ at h₁
        change s l * twistedTone m k (rot l) = _ at h₂
        rw [h₁, h₂, map_mul]
        ring
  rw [fourier_entry_apply, fourier_entry_apply]
  change (↑((a + 1 : ℕ)) : ℂ)⁻¹ * (∑ i, ∑ l, f i l) = _
  rw [hreindex]
  simp_rw [hp, ← Finset.mul_sum]
  ring

private theorem twisted_root_conj_mul_self (m : Nat) (j : Fin (a + 1)) :
    conj (twistedRoot m j) * twistedRoot m j = 1 := by
  rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, norm_twisted_root, one_pow, Complex.ofReal_one]

private theorem angle_range (m : Nat) (j : Fin (a + 1)) :
    0 ≤ twistedAngle m j ∧ twistedAngle m j < 2 * Real.pi := by
  have hpos : (0 : ℝ) < ↑a + 1 := by positivity
  have hj : (j.val : ℝ) < ↑a + 1 := by exact_mod_cast j.isLt
  have hj' : (j.val : ℝ) + 1 ≤ ↑a + 1 := by exact_mod_cast (show j.val + 1 ≤ a + 1 by omega)
  have hm : ((m % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show m % 2 ≤ 1 by omega)
  constructor
  · unfold twistedAngle
    positivity
  · unfold twistedAngle
    apply (div_lt_iff₀ hpos).2
    linarith only [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hj'),
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm)]

theorem twisted_root_injective (m : Nat) :
    Function.Injective (twistedRoot m : Fin (a + 1) → ℂ) := by
  intro j k h
  unfold twistedRoot at h
  obtain ⟨t, ht⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have he : twistedAngle m j = twistedAngle m k + (t : ℝ) * (2 * Real.pi) := by
    have hIm := congrArg Complex.im ht
    simpa [Complex.mul_im] using hIm
  have hz : t = 0 := by
    obtain ⟨hj₀, hj₁⟩ := angle_range m j
    obtain ⟨hk₀, hk₁⟩ := angle_range m k
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg' : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
      linarith only [he, hj₀, hk₁, mul_nonneg (by linarith only [Real.pi_pos] : 0 ≤ 2 * Real.pi)
        (sub_nonneg.mpr hneg')]
    · have hpos' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
      linarith only [he, hj₁, hk₀, mul_nonneg (by linarith only [Real.pi_pos] : 0 ≤ 2 * Real.pi)
        (sub_nonneg.mpr hpos')]
  rw [hz, Int.cast_zero, zero_mul, add_zero] at he
  unfold twistedAngle at he
  have hpos : (0 : ℝ) < ↑a + 1 := by positivity
  have hnum := (div_left_inj' hpos.ne').mp he
  have hv : (j.val : ℝ) = k.val := by
    have hmul : 2 * Real.pi * (j.val : ℝ) = 2 * Real.pi * (k.val : ℝ) := by linarith only [hnum]
    exact (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hmul)
  exact Fin.ext (by exact_mod_cast hv)

theorem fourier_entry_off_diagonal (m : Nat) (j k : Fin (a + 1)) (hne : j ≠ k)
    (G : Fin (a + 1) → Fin (a + 1) → ℂ) (hG : twistedConjugate m G = G) :
    fourierEntry m j k G = 0 := by
  have h := fourier_entry_conjugate m j k G
  rw [hG] at h
  have hroot : conj (twistedRoot m j) * twistedRoot m k ≠ 1 := by
    intro hroot
    have hj : conj (twistedRoot m j) ≠ 0 := by simp [twistedRoot, Complex.exp_ne_zero]
    apply hne
    apply twisted_root_injective m
    apply mul_left_cancel₀ hj
    rw [twisted_root_conj_mul_self, hroot]
  have hmul : (conj (twistedRoot m j) * twistedRoot m k - 1) * fourierEntry m j k G = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hroot)

theorem fourier_diagonal_conjugate (m : Nat) (j : Fin (a + 1)) (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    fourierEntry m j j (twistedConjugate m G) = fourierEntry m j j G := by
  rw [fourier_entry_conjugate, twisted_root_conj_mul_self, one_mul]

theorem fourier_diagonal_average (m : Nat) (j : Fin (a + 1)) (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    fourierEntry m j j (twistedAverage m G) = fourierEntry m j j G := by
  have h (k : Nat) : fourierEntry m j j ((twistedConjugate m)^[k] G) = fourierEntry m j j G := by
    induction k with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', fourier_diagonal_conjugate, ih]
  have hmean : twistedAverage m G =
      (↑((a + 1 : ℕ)) : ℂ)⁻¹ • ∑ k : Fin (a + 1), (twistedConjugate m)^[k.val] G := by
    funext i l
    simp [twistedAverage, Pi.smul_apply, Finset.sum_apply]
  have hn : (↑a + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : a + 1 ≠ 0)
  rw [hmean, map_smul, map_sum]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem fourier_entry_word (m : Nat) (w : Fin (a + 1) → Bool) (j : Fin (a + 1)) :
    fourierEntry m j j (fun i l => (wordProduct w i l : ℂ)) = (wordSpectrum m w j : ℂ) := by
  let z (i : Fin (a + 1)) := conj (twistedTone m j i) * (sign (w i) : ℂ)
  have he : (∑ i, ∑ l, conj (twistedTone m j i) * (wordProduct w i l : ℂ) * twistedTone m j l) =
      (∑ i, z i) * conj (∑ l, z l) := by
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [z, map_mul, Complex.conj_conj, Complex.conj_ofReal, wordProduct, Complex.ofReal_mul]
    ring
  rw [fourier_entry_apply, he, Complex.mul_conj, ← Complex.sq_norm]
  change (↑((a + 1 : ℕ)) : ℂ)⁻¹ * ((‖∑ i, z i‖ ^ 2 : ℝ) : ℂ) =
    ((‖∑ i, z i‖ ^ 2 / (a + 1) : ℝ) : ℂ)
  push_cast
  ring

private theorem convex_gram_linear (p : LegalWord a m → ℝ) :
    convexGram p = ∑ w : LegalWord a m, (p w : ℂ) • (fun i l => (wordProduct w.val i l : ℂ)) := by
  funext i l
  simp [convexGram, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_apply, Pi.smul_apply]

theorem fourier_diagonal_convex (m : Nat) (p : LegalWord a m → ℝ) (j : Fin (a + 1)) :
    (fourierEntry m j j (convexGram p)).re = ∑ w : LegalWord a m, p w * wordSpectrum m w.val j := by
  rw [convex_gram_linear, map_sum]
  simp_rw [map_smul, fourier_entry_word, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re]

theorem twisted_tone_exp (m : Nat) (j k : Fin (a + 1)) :
    twistedTone m j k = Complex.exp ((twistedAngle m j : ℂ) * Complex.I * k.val) := by
  rw [twistedTone, twistedRoot, ← Complex.exp_nat_mul, mul_comm (k.val : ℂ)]

theorem word_spectrum_exp (m : Nat) (w : Fin (a + 1) → Bool) (j : Fin (a + 1)) :
    wordSpectrum m w j =
      ‖∑ k, (sign (w k) : ℂ) * Complex.exp (-(twistedAngle m j : ℂ) * Complex.I * k.val)‖ ^ 2 / (a + 1) := by
  unfold wordSpectrum
  have he : (∑ k, conj (twistedTone m j k) * (sign (w k) : ℂ)) =
      ∑ k, (sign (w k) : ℂ) * Complex.exp (-(twistedAngle m j : ℂ) * Complex.I * k.val) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [twisted_tone_exp, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, mul_neg, neg_mul]
    rw [mul_comm]
  rw [he]

theorem fourier_entry_inner (m : Nat) (j k : Fin (a + 1)) (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    fourierEntry m j k G = inner ℂ (fourierVector m j)
      (WithLp.toLp 2 fun i => ∑ l, G i l * fourierVector m k l) := by
  let c : ℂ := ((Real.sqrt (a + 1))⁻¹ : ℝ)
  have hc : conj c = c := Complex.conj_ofReal _
  have hcsq : c * c = (↑((a + 1 : ℕ)) : ℂ)⁻¹ := by
    change ((↑((Real.sqrt (a + 1))⁻¹ : ℝ) : ℂ) * _) = _
    rw [← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt (by positivity)]
    simp
  rw [fourier_entry_apply, PiLp.inner_apply, ← hcsq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  change c * c * (∑ l, conj (twistedTone m j i) * G i l * twistedTone m k l) =
    (∑ l, G i l * (c * twistedTone m k l)) * conj (c * twistedTone m j i)
  rw [map_mul, hc, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

private def identityGram (a : Nat) (i j : Fin (a + 1)) : ℂ := if i = j then 1 else 0

private theorem conjugate_identity (m a : Nat) : twistedConjugate m (identityGram a) = identityGram a := by
  funext i j
  by_cases h : i = j
  · subst j
    simp only [twistedConjugate, identityGram]
    cases boundaryTwist m i <;> norm_num [sign]
  · simp [twistedConjugate, identityGram, h]

theorem fourier_orthonormal (m : Nat) : Orthonormal ℂ (fourierVector (a := a) m) := by
  rw [orthonormal_iff_ite]
  intro j k
  have he : fourierEntry m j k (identityGram a) = inner ℂ (fourierVector m j) (fourierVector m k) := by
    rw [fourier_entry_inner]
    congr 1
    apply PiLp.ext
    intro i
    change (∑ l, identityGram a i l * fourierVector m k l) = fourierVector m k i
    simp [identityGram]
  rw [← he]
  by_cases h : j = k
  · subst k
    have hterm (i : Fin (a + 1)) : conj (twistedTone m j i) * twistedTone m j i = 1 := by
      simp only [twistedTone, map_pow, ← mul_pow, twisted_root_conj_mul_self, one_pow]
    have hs : ∀ i : Fin (a + 1),
        (∑ l, conj (twistedTone m j i) * identityGram a i l * twistedTone m j l) = 1 := by
      intro i
      simp [identityGram, mul_ite, ite_mul, hterm]
    rw [fourier_entry_apply]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  · rw [fourier_entry_off_diagonal m j k h _ (conjugate_identity m a), ite_eq_right h]

theorem exists_fourier_basis (m : Nat) :
    ∃ b : OrthonormalBasis (Fin (a + 1)) ℂ (EuclideanSpace ℂ (Fin (a + 1))),
      ∀ j, b j = fourierVector m j := by
  let b := basisOfLinearIndependentOfCardEqFinrank' _
    (fourier_orthonormal (a := a) m).linearIndependent (by simp)
  have hb : (b : Fin (a + 1) → EuclideanSpace ℂ (Fin (a + 1))) = fourierVector m := by
    simp [b]
  have horth : Orthonormal ℂ b := by rw [hb]; exact fourier_orthonormal m
  refine ⟨b.toOrthonormalBasis horth, fun j => ?_⟩
  have h := congrFun hb j
  simpa using h

/-- In the twisted Fourier basis, diagonals of conjugation-invariant feasible
Grams form exactly the convex hull of the legal word spectra. -/
theorem twisted_spectrum_convex (m : Nat) (spectrum : Fin (a + 1) → ℝ) :
    (∃ G : Fin (a + 1) → Fin (a + 1) → ℂ,
      PureBatchGram m G ∧ twistedConjugate m G = G ∧ ∀ j, (fourierEntry m j j G).re = spectrum j) ↔
    ∃ p : LegalWord a m → ℝ, (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧
      ∀ j, (∑ w, p w * wordSpectrum m w.val j) = spectrum j := by
  constructor
  · rintro ⟨G, hG, _, hspectrum⟩
    obtain ⟨p, hp, hmass, rfl⟩ := (pure_batch_gram_iff _).mp hG
    exact ⟨p, hp, hmass, fun j => (fourier_diagonal_convex _ _ _).symm.trans (hspectrum j)⟩
  · rintro ⟨p, hp, hmass, hspectrum⟩
    have hG : PureBatchGram m (convexGram p) := (pure_batch_gram_iff _).mpr ⟨p, hp, hmass, rfl⟩
    refine ⟨twistedAverage m (convexGram p), twisted_average_feasible hG,
      twisted_average_invariant _ _, fun j => ?_⟩
    rw [fourier_diagonal_average, fourier_diagonal_convex, hspectrum]

end NPOracle.PhaseGram
