import Theoretical.Encryption.InnerMatrixSchemeLaws
import MathlibImports

/-! # Concrete deterministic inner decryption correctness

These statements concern the actual circular-distance decoder of original §4.3.
The strict noise margin excludes a nearest-center tie. No probabilistic or
cryptographic hypothesis is used, and the modulus need only be odd and > 1.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators

/-- The executable circular distance agrees with the minimum absolute lift. -/
theorem circularDistance_eq_natAbs (c : Config) (x y : ZMod c.q) :
    circularDistance c x y = (x - y).valMinAbs.natAbs := by
  rw [circularDistance, ZMod.valMinAbs_natAbs_eq_min]
  have he : y - x = -(x - y) := by ring
  rw [he, ZMod.neg_val]
  by_cases h : x - y = 0
  · simp [h]
  · simp [h]

theorem circularDistance_comm (c : Config) (x y : ZMod c.q) :
    circularDistance c x y = circularDistance c y x := min_comm _ _

theorem circularDistance_add_right (c : Config) (x y z : ZMod c.q) :
    circularDistance c (x + z) (y + z) = circularDistance c x y := by
  simp only [circularDistance, add_sub_add_right_eq_sub]

/-- A triangle inequality for the literal implementation, not an abstract substitute. -/
theorem circularDistance_triangle (c : Config) (x y z : ZMod c.q) :
    circularDistance c x z ≤ circularDistance c x y + circularDistance c y z := by
  simp only [circularDistance_eq_natAbs]
  calc
    (x - z).valMinAbs.natAbs = ((x - y) + (y - z)).valMinAbs.natAbs := by ring_nf
    _ ≤ ((x - y).valMinAbs + (y - z).valMinAbs).natAbs :=
      ZMod.natAbs_valMinAbs_add_le _ _
    _ ≤ (x - y).valMinAbs.natAbs + (y - z).valMinAbs.natAbs :=
      Int.natAbs_add_le _ _

/-- Modular wraparound can only decrease the distance of an integer to zero. -/
theorem circularDistance_intCast_le (c : Config) (E : Int) :
    circularDistance c (E : ZMod c.q) 0 ≤ E.natAbs := by
  rw [circularDistance_eq_natAbs, sub_zero]
  exact ZMod.natAbs_min_of_le_div_two c.q _ E (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)

/-- The separation of the two actual message centers. -/
theorem circularDistance_centers (c : Config) :
    circularDistance c (c.delta : ZMod c.q) 0 = c.delta := by
  rw [circularDistance_eq_natAbs, sub_zero,
    ZMod.valMinAbs_natCast_of_le_half (show c.delta ≤ c.q / 2 by
      unfold Config.delta
      omega), Int.natAbs_natCast]

/-- The centered integer error for arbitrary concrete encryption randomness. -/
def randomnessError (c : Config) (sk : SecretKey c) (r : Randomness c) : Int :=
  r.2.2.2 - ∑ i, (if sk.1 i then (1 : Int) else 0) * r.2.1 i -
    ∑ i, sk.2 i * r.2.2.1 i

theorem encryption_residual_integer (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) (b : Bool) (r : Randomness c) :
    residual c sk (encrypt c pk b r) =
      (c.delta : ZMod c.q) * bitScalar c b + (randomnessError c sk r : ZMod c.q) := by
  rw [encryption_residual c pk sk hk]
  simp only [randomnessError, Int.cast_sub, Int.cast_sum, Int.cast_mul, dotProduct,
    bitScalar, Int.cast_ite, Int.cast_one, Int.cast_zero]
  ring

/-- Parsing a finite encryption tape gives exactly the previously defined integer error. -/
theorem randomnessError_parseEncryptionTape (c : Config) (sk : SecretKey c)
    (tape : EncryptionTape c) :
    randomnessError c sk (parseEncryptionTape c tape) = errorInteger c sk tape := rfl

/-- A false message is strictly closer to zero under the half-separation margin. -/
theorem zero_center_strict (c : Config) (E : Int) (hE : 2 * E.natAbs < c.delta) :
    circularDistance c (E : ZMod c.q) 0 <
      circularDistance c (E : ZMod c.q) (c.delta : ZMod c.q) := by
  have hnorm := circularDistance_intCast_le c E
  have htri := circularDistance_triangle c (c.delta : ZMod c.q) (E : ZMod c.q) 0
  rw [circularDistance_centers, circularDistance_comm c (c.delta : ZMod c.q)] at htri
  omega

/-- A true message is strictly closer to delta under the same margin. -/
theorem delta_center_strict (c : Config) (E : Int) (hE : 2 * E.natAbs < c.delta) :
    circularDistance c ((c.delta : ZMod c.q) + E) (c.delta : ZMod c.q) <
      circularDistance c ((c.delta : ZMod c.q) + E) 0 := by
  have hd : circularDistance c ((c.delta : ZMod c.q) + E) (c.delta : ZMod c.q) =
      circularDistance c (E : ZMod c.q) 0 := by
    simpa only [zero_add, add_comm] using
      circularDistance_add_right c (E : ZMod c.q) 0 (c.delta : ZMod c.q)
  have hnorm := circularDistance_intCast_le c E
  have htri := circularDistance_triangle c (c.delta : ZMod c.q)
    ((c.delta : ZMod c.q) + E) 0
  rw [circularDistance_centers, circularDistance_comm c (c.delta : ZMod c.q), hd] at htri
  rw [hd]
  omega

/-- Decoder correctness from a centered residual and a strict half-separation margin. -/
theorem decrypt_eq_of_residual (c : Config) (sk : SecretKey c) (ct : Ciphertext c)
    (b : Bool) (E : Int)
    (hr : residual c sk ct = (c.delta : ZMod c.q) * bitScalar c b + E)
    (hE : 2 * E.natAbs < c.delta) : decrypt c sk ct = b := by
  cases b
  · have h := zero_center_strict c E hE
    simp only [decrypt, hr, bitScalar, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    exact decide_eq_false (not_lt_of_ge h.le)
  · have h := delta_center_strict c E hE
    simp only [decrypt, hr, bitScalar, ↓reduceIte, mul_one]
    exact decide_eq_true h

/-- For odd q, the original quarter-modulus margin is the half-center margin. -/
theorem half_separation_of_quarter_margin (c : Config) (hq : Odd c.q) (E : Int)
    (hE : 4 * E.natAbs < c.q - 1) : 2 * E.natAbs < c.delta := by
  have hodd := Nat.odd_iff.mp hq
  unfold Config.delta
  omega

/-- Every valid honest key decrypts the actual concrete encryption correctly. -/
theorem decrypt_encrypt_of_small_error (c : Config) (hq : Odd c.q)
    (pk : PublicKey c) (sk : SecretKey c) (hk : ValidKey c pk sk)
    (b : Bool) (r : Randomness c)
    (hE : 4 * (randomnessError c sk r).natAbs < c.q - 1) :
    decrypt c sk (encrypt c pk b r) = b :=
  decrypt_eq_of_residual c sk _ b _ (encryption_residual_integer c pk sk hk b r)
    (half_separation_of_quarter_margin c hq _ hE)

/-- The same theorem for every actual finite sampler tape, without conditioning. -/
theorem decrypt_encryptTape_of_small_error (c : Config) (hq : Odd c.q)
    (pk : PublicKey c) (sk : SecretKey c) (hk : ValidKey c pk sk)
    (b : Bool) (tape : EncryptionTape c)
    (hE : 4 * (errorInteger c sk tape).natAbs < c.q - 1) :
    decrypt c sk (encryptTape c pk b tape) = b :=
  decrypt_eq_of_residual c sk _ b _ (encryptTape_residual_integer c pk sk hk b tape)
    (half_separation_of_quarter_margin c hq _ hE)

/-- The complete noise index, including the independent final scalar error. -/
abbrev ErrorIndex (c : Config) := Unit ⊕ Column c

/-- Coefficients of E: the scalar coefficient is 1; the others are -x and -z. -/
def errorCoefficient (c : Config) (sk : SecretKey c) : ErrorIndex c → Int :=
  Sum.elim (fun _ => 1) (fun i => -secretIntegerVector c sk i)

def errorCoordinates (c : Config) (r : Randomness c) : ErrorIndex c → Int :=
  Sum.elim (fun _ => r.2.2.2) (Sum.elim r.2.1 r.2.2.1)

/-- The integer error is exactly the weighted sum of all original noise coordinates. -/
theorem randomnessError_eq_sum (c : Config) (sk : SecretKey c) (r : Randomness c) :
    randomnessError c sk r = ∑ i, errorCoefficient c sk i * errorCoordinates c r i := by
  simp only [randomnessError, errorCoefficient, errorCoordinates, secretIntegerVector,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

theorem randomnessError_real_eq_sum (c : Config) (sk : SecretKey c) (r : Randomness c) :
    (randomnessError c sk r : ℝ) =
      ∑ i, (errorCoefficient c sk i : ℝ) * (errorCoordinates c r i : ℝ) := by
  exact_mod_cast randomnessError_eq_sum c sk r

/-- The extra scalar error contributes precisely one to the squared norm. -/
theorem errorCoefficient_normSq (c : Config) (sk : SecretKey c) :
    (∑ i, errorCoefficient c sk i ^ 2) = 1 + secretNormSq c sk := by
  simp [errorCoefficient, Fintype.sum_sum_type, secretNormSq]

/-- Exact original coefficient norm before modular reduction. -/
theorem errorCoefficient_normSq_eq (c : Config) (sk : SecretKey c) :
    (∑ i, errorCoefficient c sk i ^ 2) =
      1 + (weight sk.1 : Int) + ∑ j, sk.2 j ^ 2 := by
  rw [errorCoefficient_normSq, secretNormSq_eq]
  simp only [KEWitnessEncoding.normSq]
  ring

/-- The concrete variance coefficient is bounded by the original 1+K0 budget. -/
theorem errorCoefficient_normSq_le (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) (hz : KEWitnessEncoding.normSq sk.2 ≤ (c.radius : Int) ^ 2) :
    (∑ i, errorCoefficient c sk i ^ 2) ≤ 1 + (c.K0 : Int) := by
  rw [errorCoefficient_normSq]
  have hbound := secretNormSq_le_K0 c pk sk hk hz
  omega

theorem errorCoefficient_real_normSq_eq (c : Config) (sk : SecretKey c) :
    (∑ i, (errorCoefficient c sk i : ℝ) ^ 2) =
      1 + (weight sk.1 : ℝ) + ∑ j, (sk.2 j : ℝ) ^ 2 := by
  exact_mod_cast errorCoefficient_normSq_eq c sk

theorem errorCoefficient_real_normSq_le (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) (hz : KEWitnessEncoding.normSq sk.2 ≤ (c.radius : Int) ^ 2) :
    (∑ i, (errorCoefficient c sk i : ℝ) ^ 2) ≤ 1 + (c.K0 : ℝ) := by
  exact_mod_cast errorCoefficient_normSq_le c pk sk hk hz

/-- Integer-absolute-value form of the quarter-modulus margin. -/
theorem quarter_margin_iff_abs (c : Config) (E : Int) :
    4 * E.natAbs < c.q - 1 ↔ (4 : Int) * |E| < (c.q : Int) - 1 := by
  rw [← Int.natCast_natAbs]
  have := c.q_pos
  omega

/-- Real-valued form of the same exact strict margin used in the Gaussian tail. -/
theorem quarter_margin_iff_real (c : Config) (E : Int) :
    4 * E.natAbs < c.q - 1 ↔ |(E : ℝ)| < ((c.q : ℝ) - 1) / 4 := by
  rw [quarter_margin_iff_abs]
  have hcast : ((4 : Int) * |E| < (c.q : Int) - 1) ↔
      (4 : ℝ) * |(E : ℝ)| < (c.q : ℝ) - 1 := by
    norm_cast
  rw [hcast]
  constructor <;> intro h <;> linarith

/-- Direct original real-threshold statement for the actual encryption. -/
theorem decrypt_encrypt_of_abs_error_lt (c : Config) (hq : Odd c.q)
    (pk : PublicKey c) (sk : SecretKey c) (hk : ValidKey c pk sk)
    (b : Bool) (r : Randomness c)
    (hE : |(randomnessError c sk r : ℝ)| < ((c.q : ℝ) - 1) / 4) :
    decrypt c sk (encrypt c pk b r) = b :=
  decrypt_encrypt_of_small_error c hq pk sk hk b r ((quarter_margin_iff_real c _).mpr hE)

/-- A decryption failure is contained in the concrete large-error event. -/
theorem decrypt_failure_implies_large_error (c : Config) (hq : Odd c.q)
    (pk : PublicKey c) (sk : SecretKey c) (hk : ValidKey c pk sk)
    (b : Bool) (r : Randomness c) (hfail : decrypt c sk (encrypt c pk b r) ≠ b) :
    ((c.q : ℝ) - 1) / 4 ≤ |(randomnessError c sk r : ℝ)| := by
  by_contra h
  exact hfail (decrypt_encrypt_of_abs_error_lt c hq pk sk hk b r (lt_of_not_ge h))

theorem decryptTape_failure_implies_large_error (c : Config) (hq : Odd c.q)
    (pk : PublicKey c) (sk : SecretKey c) (hk : ValidKey c pk sk)
    (b : Bool) (tape : EncryptionTape c) (hfail : decrypt c sk (encryptTape c pk b tape) ≠ b) :
    ((c.q : ℝ) - 1) / 4 ≤ |(errorInteger c sk tape : ℝ)| := by
  by_contra h
  exact hfail (decrypt_encryptTape_of_small_error c hq pk sk hk b tape
    ((quarter_margin_iff_real c _).mpr (lt_of_not_ge h)))

/-- Pointwise deterministic correctness transfers directly to the actual finite tape law. -/
theorem errorProbability_le_large_error_probability (c : Config) (hq : Odd c.q)
    (pk : PublicKey c) (sk : SecretKey c) (hk : ValidKey c pk sk) (b : Bool) :
    errorProbability c pk sk b ≤
      (FiniteRealLaw.uniform (EncryptionTape c)).prob
        (fun tape => ((c.q : ℝ) - 1) / 4 ≤ |(errorInteger c sk tape : ℝ)|) := by
  rw [errorProbability_all_tapes]
  exact FiniteRealLaw.prob_mono _ (fun tape h =>
    decryptTape_failure_implies_large_error c hq pk sk hk b tape h)

/-- The original compiler's generated prime is odd, proved from its interval. -/
theorem ofCompiler_q_odd (p : Compiler.Parameters) : Odd (Config.ofCompiler p).q := by
  change Odd p.q
  apply (Compiler.parameter_prime_minimum p).1.odd_of_ne_two
  have hn := Compiler.parameter_n_pos p
  have hq := (Compiler.parameter_prime_interval p).1
  nlinarith

namespace Generated
variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

/-- Concrete correctness for every compiler tape, key tape and small-error encryption tape. -/
theorem every_tape_decrypt_correct (point : Fin a → Bool) (code : Fin s → Bool)
    (data : Data g N) (hp : g.eval code point = true) (b : Bool)
    (tape : EncryptionTape (config g N))
    (hE : 4 * (errorInteger (config g N) (secret g N point code data) tape).natAbs <
      (config g N).q - 1) :
    decrypt (config g N) (secret g N point code data)
      (encryptTape (config g N) (publish g N code data) b tape) = b :=
  decrypt_encryptTape_of_small_error (config g N)
    (ofCompiler_q_odd (CompiledPublicData.parameters g N)) _ _
    (every_tape_valid g N point code data hp) b tape hE

/-- Every generated honest secret has exactly the variance coefficient used in §4.3. -/
theorem every_tape_errorCoefficient_normSq_le (point : Fin a → Bool) (code : Fin s → Bool)
    (data : Data g N) (hp : g.eval code point = true) :
    (∑ i, errorCoefficient (config g N) (secret g N point code data) i ^ 2) ≤
      1 + ((config g N).K0 : Int) := by
  rw [errorCoefficient_normSq]
  have hbound := every_tape_norm_bound g N point code data hp
  omega

end Generated
end NuSeal.InnerMatrixScheme

#print axioms NuSeal.InnerMatrixScheme.circularDistance_eq_natAbs
#print axioms NuSeal.InnerMatrixScheme.circularDistance_comm
#print axioms NuSeal.InnerMatrixScheme.circularDistance_add_right
#print axioms NuSeal.InnerMatrixScheme.circularDistance_triangle
#print axioms NuSeal.InnerMatrixScheme.circularDistance_intCast_le
#print axioms NuSeal.InnerMatrixScheme.circularDistance_centers
#print axioms NuSeal.InnerMatrixScheme.encryption_residual_integer
#print axioms NuSeal.InnerMatrixScheme.randomnessError_parseEncryptionTape
#print axioms NuSeal.InnerMatrixScheme.zero_center_strict
#print axioms NuSeal.InnerMatrixScheme.delta_center_strict
#print axioms NuSeal.InnerMatrixScheme.decrypt_eq_of_residual
#print axioms NuSeal.InnerMatrixScheme.half_separation_of_quarter_margin
#print axioms NuSeal.InnerMatrixScheme.decrypt_encrypt_of_small_error
#print axioms NuSeal.InnerMatrixScheme.decrypt_encryptTape_of_small_error
#print axioms NuSeal.InnerMatrixScheme.randomnessError_eq_sum
#print axioms NuSeal.InnerMatrixScheme.randomnessError_real_eq_sum
#print axioms NuSeal.InnerMatrixScheme.errorCoefficient_normSq
#print axioms NuSeal.InnerMatrixScheme.errorCoefficient_normSq_eq
#print axioms NuSeal.InnerMatrixScheme.errorCoefficient_normSq_le
#print axioms NuSeal.InnerMatrixScheme.errorCoefficient_real_normSq_eq
#print axioms NuSeal.InnerMatrixScheme.errorCoefficient_real_normSq_le
#print axioms NuSeal.InnerMatrixScheme.quarter_margin_iff_abs
#print axioms NuSeal.InnerMatrixScheme.quarter_margin_iff_real
#print axioms NuSeal.InnerMatrixScheme.decrypt_encrypt_of_abs_error_lt
#print axioms NuSeal.InnerMatrixScheme.decrypt_failure_implies_large_error
#print axioms NuSeal.InnerMatrixScheme.decryptTape_failure_implies_large_error
#print axioms NuSeal.InnerMatrixScheme.errorProbability_le_large_error_probability
#print axioms NuSeal.InnerMatrixScheme.ofCompiler_q_odd
#print axioms NuSeal.InnerMatrixScheme.Generated.every_tape_decrypt_correct
#print axioms NuSeal.InnerMatrixScheme.Generated.every_tape_errorCoefficient_normSq_le
