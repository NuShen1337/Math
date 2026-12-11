import Theoretical.Probability.GaussianNoiseProductSampler
import Theoretical.Probability.GaussianNoiseProductChernoff
import Theoretical.Encryption.InnerMatrixNumericalBounds
import Theoretical.Encryption.InnerMatrixMajority

/-! # Actual original M reliability, from the finite program to the final bound

For every fixed honest key, all complete finite encryption tapes are retained.
The proved sampler comparison is charged once for m+k+1 noise coordinates;
residue randomness cancels exactly. Repetition uses fresh complete tapes.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

/-- The original full single-ciphertext numerical bound. -/
noncomputable def noiseErrorBound (c : Config) : ℝ :=
  2 * Real.exp (-(((c.q : ℝ)-1)/4)^2 /
      (2*(c.n : ℝ)^2*(1+(c.K0 : ℝ)))) +
    ((c.m+c.k+1 : Nat) : ℝ) * ((2 : ℝ)^(4*c.n))⁻¹

/-- Exact finite-tape error probability, derived without a Gaussian-tail or
sampler-distance premise. The only key conditions are the real modular key
relation and the original integer shortness bound. -/
theorem errorProbability_le_noiseErrorBound (c : Config) (hn : 16≤c.n) (hq : Odd c.q)
    (pk : PublicKey c) (sk : SecretKey c) (hk : ValidKey c pk sk)
    (hz : KEWitnessEncoding.normSq sk.2 ≤ (c.radius : Int)^2) (b : Bool) :
    errorProbability c pk sk b ≤ noiseErrorBound c := by
  have hr : 0 ≤ ((c.q : ℝ)-1)/4 := by
    have hqpos : (1 : ℝ) ≤ c.q := by exact_mod_cast c.q_pos
    linarith
  have ht := actualNoise_product_weighted_abs_tail_le_sqNormBound c hn c.noiseDimension
    (errorTapeCoefficients c sk) (1+(c.K0 : ℝ)) (((c.q : ℝ)-1)/4)
    (by positivity) (errorTapeCoefficients_normSq_le c pk sk hk hz) hr
  have he : (uniform (EncryptionTape c)).prob
      (fun tape => ((c.q : ℝ)-1)/4 ≤ |(errorInteger c sk tape : ℝ)|) =
      ((actualNoiseLaw c).productPower c.noiseDimension).prob
        (fun x => ((c.q : ℝ)-1)/4 ≤ |weightedNoiseSum (errorTapeCoefficients c sk) x|) := by
    simp_rw [errorInteger_real_eq_fin_sum]
    exact encryptionTape_product_probability c
      (fun x => ((c.q : ℝ)-1)/4 ≤ |∑ i, errorTapeCoefficients c sk i * (x i : ℝ)|)
  have h := (errorProbability_le_large_error_probability c hq pk sk hk b).trans (he ▸ ht)
  simpa only [noiseErrorBound, Config.noiseDimension, mul_assoc] using h

/-- The original min{1, tail+sampling} statement for the actual sampler. -/
theorem errorProbability_le_min_noiseErrorBound (c : Config) (hn : 16≤c.n) (hq : Odd c.q)
    (pk : PublicKey c) (sk : SecretKey c) (hk : ValidKey c pk sk)
    (hz : KEWitnessEncoding.normSq sk.2 ≤ (c.radius : Int)^2) (b : Bool) :
    errorProbability c pk sk b ≤ min 1 (noiseErrorBound c) := by
  exact le_min ((ciphertextLaw c pk b).prob_le_one _)
    (errorProbability_le_noiseErrorBound c hn hq pk sk hk hz b)

/-- All original compiler parameters satisfy the strict numerical threshold. -/
theorem ofCompiler_noiseErrorBound_lt_quarter (p : Compiler.Parameters) :
    noiseErrorBound (Config.ofCompiler p) < 1/4 :=
  ofCompiler_original_noise_budget_lt_quarter p

theorem ofCompiler_errorProbability_lt_quarter (p : Compiler.Parameters)
    (pk : PublicKey (Config.ofCompiler p)) (sk : SecretKey (Config.ofCompiler p))
    (hk : ValidKey (Config.ofCompiler p) pk sk)
    (hz : KEWitnessEncoding.normSq sk.2 ≤ ((Config.ofCompiler p).radius : Int)^2) (b : Bool) :
    errorProbability (Config.ofCompiler p) pk sk b < 1/4 :=
  (errorProbability_le_noiseErrorBound _
    (by have := Compiler.parameter_n_min p; change 16≤p.n; omega)
    (ofCompiler_q_odd p) pk sk hk hz b).trans_lt (ofCompiler_noiseErrorBound_lt_quarter p)

/-- The actual serialized repeated ciphertext has strict 2^-N error per fixed
honest key. The sampler term has already been included in the single-trial law. -/
theorem ofCompiler_repeated_error_lt (p : Compiler.Parameters) (N : Nat)
    (pk : PublicKey (Config.ofCompiler p)) (sk : SecretKey (Config.ofCompiler p))
    (hk : ValidKey (Config.ofCompiler p) pk sk)
    (hz : KEWitnessEncoding.normSq sk.2 ≤ ((Config.ofCompiler p).radius : Int)^2) (b : Bool) :
    (repeatedPayloadLaw (Config.ofCompiler p) (reliableRepetitions N) pk b).prob
      (fun ct => repeatDecrypt (Config.ofCompiler p) (reliableRepetitions N) sk ct ≠ some b) <
        ((2 : ℝ)^N)⁻¹ :=
  reliable_repeated_error_lt _ (ofCompiler_fits p) N pk sk b
    (ofCompiler_errorProbability_lt_quarter p pk sk hk hz b).le

namespace Generated
variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

/-- Every concrete honest Comp/M key tape has this actual single-bit reliability. -/
theorem every_tape_error_lt_quarter (point : Fin a → Bool) (code : Fin s → Bool)
    (data : Data g N) (hp : g.eval code point = true) (b : Bool) :
    errorProbability (config g N) (publish g N code data) (secret g N point code data) b < 1/4 := by
  apply ofCompiler_errorProbability_lt_quarter (CompiledPublicData.parameters g N) _ _
    (every_tape_valid g N point code data hp)
  have h := (answer_relation g N point code data.1 hp).2
  rw [statement_radius] at h
  exact h

/-- End-to-end original M reliability for every honest full compiler/inner key,
with its literal serialization and prescribed repeated-tape program. -/
theorem every_tape_repeated_error_lt (point : Fin a → Bool) (code : Fin s → Bool)
    (data : Data g N) (hp : g.eval code point = true) (b : Bool) :
    (repeatedPayloadLaw (config g N) (reliableRepetitions N) (publish g N code data) b).prob
      (fun ct => repeatDecrypt (config g N) (reliableRepetitions N)
        (secret g N point code data) ct ≠ some b) < ((2 : ℝ)^N)⁻¹ :=
  reliable_repeated_error_lt _ (ofCompiler_fits _) N _ _ b
    (every_tape_error_lt_quarter g N point code data hp b).le

end Generated
end NuSeal.InnerMatrixScheme
