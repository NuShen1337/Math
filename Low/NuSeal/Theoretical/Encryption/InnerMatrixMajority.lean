import Theoretical.Encryption.InnerMatrixSchemePayload
import Theoretical.Probability.FiniteConcentration
import Theoretical.Transfer.EstimatorBudget

/-! # Honest fixed-key reliability under complete-tape independent repetition

The premise is the actual single-ciphertext error probability, including all
finite sampler effects. Repetition introduces no second sampler-error charge.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

/-- Wrong majority on an odd number of bits requires at least half errors. -/
theorem majority_wrong_half {R : Nat} (hR : Odd R) (bits : Fin R → Bool) (b : Bool)
    (h : majority bits ≠ b) : R ≤ 2 * weight (fun i => decide (bits i ≠ b)) := by
  have hc : weight (fun i => !bits i) + weight bits = R := by
    rw [weight, weight, ← Finset.sum_add_distrib]
    have hi : ∀ i, (if !bits i then 1 else 0) + (if bits i then 1 else 0) = 1 := by
      intro i; cases bits i <;> rfl
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  obtain ⟨s,hs⟩ := hR
  cases b
  · have hh : R/2 < weight bits := by simpa [majority] using h
    have he : (fun i => decide (bits i ≠ false)) = bits := by funext i; cases bits i <;> rfl
    rw [he]
    omega
  · have hh : weight bits ≤ R/2 := by
      have ht : ¬ R/2 < weight bits := by simpa [majority] using h
      omega
    have he : (fun i => decide (bits i ≠ true)) = (fun i => !bits i) := by
      funext i; cases bits i <;> rfl
    rw [he]
    omega

/-- One-sided Hoeffding at an actual Bernoulli error at most one quarter. -/
theorem iid_error_half_le {Ω : Type*} [Fintype Ω] (μ : FiniteRealLaw Ω)
    (error : Ω → Bool) (R : Nat) (hp : μ.testAcceptance error ≤ 1/4) :
    (μ.iid R).prob (fun xs => (R : ℝ)/2 ≤ (sampleCount error xs : ℝ)) ≤
      Real.exp (-(R : ℝ)/8) := by
  have hh := μ.iid_sum_upper_le_of_mgf
    (fun w => bernoulliValue error w - μ.testAcceptance error) R
    (μ.bernoulli_mgf_le error) (1/4) (by norm_num)
  have hi : (μ.iid R).prob (fun xs => (R : ℝ)/2 ≤ (sampleCount error xs : ℝ)) ≤
      (μ.iid R).prob (fun xs => (R : ℝ)*(1/4) ≤
        ∑ i, (bernoulliValue error (xs i) - μ.testAcceptance error)) := by
    apply prob_mono
    intro xs hx
    have hcount : (∑ i, bernoulliValue error (xs i)) = (sampleCount error xs : ℝ) := by
      unfold sampleCount
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases he : error (xs i) <;> simp [bernoulliValue, he]
    rw [Finset.sum_sub_distrib, hcount, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    linarith
  convert hi.trans hh using 1
  congr 1
  ring

/-- The actual serialized decoder, for every fixed key and fixed plaintext. -/
theorem repeated_error_le (c : Config) (hc : c.Fits) (R : Nat) (hR : Odd R)
    (pk : PublicKey c) (sk : SecretKey c) (b : Bool)
    (hp : errorProbability c pk sk b ≤ 1/4) :
    (repeatedPayloadLaw c R pk b).prob (fun ct => repeatDecrypt c R sk ct ≠ some b) ≤
      Real.exp (-(R : ℝ)/8) := by
  rw [repeatedPayloadLaw, prob_map, repeatedTape_independent]
  let error : EncryptionTape c → Bool := fun tape => decide (decrypt c sk (encryptTape c pk b tape) ≠ b)
  have hep : (uniform (EncryptionTape c)).testAcceptance error = errorProbability c pk sk b := by
    rw [errorProbability_all_tapes]
    simp only [testAcceptance, error, decide_eq_true_eq]
  have hhalf := iid_error_half_le (uniform (EncryptionTape c)) error R (hep ▸ hp)
  apply le_trans ?_ hhalf
  apply prob_mono
  intro tapes ht
  rw [repeatDecrypt_encrypt c hc] at ht
  have hw : majority (fun i => decrypt c sk (encryptTape c pk b (tapes i))) ≠ b := by
    simpa only [ne_eq, Option.some.injEq] using ht
  have hcount := majority_wrong_half hR _ b hw
  have he : weight (fun i => decide (decrypt c sk (encryptTape c pk b (tapes i)) ≠ b)) =
      sampleCount error tapes := rfl
  rw [he] at hcount
  have hr : (R : ℝ) ≤ 2*(sampleCount error tapes : ℝ) := by exact_mod_cast hcount
  linarith

/-- The prescribed odd repetition count gives a strict 2^-N error bound. -/
theorem reliableRepetitions_exp_bound (N : Nat) :
    Real.exp (-(reliableRepetitions N : ℝ)/8) < ((2 : ℝ)^N)⁻¹ := by
  have hn : -(reliableRepetitions N : ℝ)/8 < -(N : ℝ) := by
    unfold reliableRepetitions
    push_cast
    linarith
  have he := Real.exp_lt_exp.mpr hn
  have hb := exp_neg_nat_le_half_pow N
  have hid : ((1 : ℝ)/2)^N = ((2 : ℝ)^N)⁻¹ := by simp [one_div, inv_pow]
  rw [hid] at hb
  exact he.trans_le hb

theorem reliable_repeated_error_lt (c : Config) (hc : c.Fits) (N : Nat)
    (pk : PublicKey c) (sk : SecretKey c) (b : Bool)
    (hp : errorProbability c pk sk b ≤ 1/4) :
    (repeatedPayloadLaw c (reliableRepetitions N) pk b).prob
      (fun ct => repeatDecrypt c (reliableRepetitions N) sk ct ≠ some b) < ((2 : ℝ)^N)⁻¹ :=
  (repeated_error_le c hc _ (reliableRepetitions_odd N) pk sk b hp).trans_lt
    (reliableRepetitions_exp_bound N)

end NuSeal.InnerMatrixScheme
