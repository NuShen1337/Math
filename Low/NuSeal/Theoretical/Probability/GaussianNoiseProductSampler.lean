import Theoretical.Probability.GaussianNoiseProduct
import Theoretical.Encryption.InnerMatrixCorrectness

/-! # Exact complete-tape law for every independent integer noise coordinate -/
namespace NuSeal
open scoped BigOperators
namespace CountableRealLaw
variable {A B Ω : Type*}

@[ext] theorem ext (μ ν : CountableRealLaw A) (h : μ.weight = ν.weight) : μ = ν := by
  cases μ
  cases ν
  simp_all

/-- Push a finite experiment into any countable outcome domain. -/
noncomputable def finitePushforward [Fintype Ω] (μ : FiniteRealLaw Ω) (f : Ω → A) :
    CountableRealLaw A := by
  classical
  let w := fun a => ∑ ω, if a = f ω then μ.weight ω else 0
  have hs (ω : Ω) : Summable (fun a => if a = f ω then μ.weight ω else 0) :=
    (hasSum_ite_eq (f ω) (μ.weight ω)).summable
  refine ⟨w, ?_, summable_sum (fun ω _ => hs ω), ?_⟩
  · intro a
    exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [μ.nonneg]
  · dsimp [w]
    rw [Summable.tsum_finsetSum (fun ω _ => hs ω)]
    simpa using μ.total

theorem finitePushforward_weight [Fintype Ω] (μ : FiniteRealLaw Ω) (f : Ω → A) (a : A) :
    (finitePushforward μ f).weight a = μ.prob (fun ω => f ω = a) := by
  classical
  simp only [finitePushforward, FiniteRealLaw.prob, FiniteRealLaw.expect,
    FiniteRealLaw.indicator, mul_ite, mul_one, mul_zero, eq_comm]

theorem finitePushforward_prob [Fintype Ω] (μ : FiniteRealLaw Ω) (f : Ω → A) (G : A → Prop) :
    (finitePushforward μ f).prob G = μ.prob (fun ω => G (f ω)) := by
  classical
  have hs (ω : Ω) : Summable (fun a => if a = f ω then
      (if G (f ω) then μ.weight ω else 0) else 0) := (hasSum_ite_eq _ _).summable
  have hp (a : A) : (if G a then ∑ ω, if a = f ω then μ.weight ω else 0 else 0) =
      ∑ ω, if a = f ω then (if G (f ω) then μ.weight ω else 0) else 0 := by
    calc
      _ = ∑ ω, if G a then (if a = f ω then μ.weight ω else 0) else 0 := by
        split_ifs <;> simp
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : a = f ω
    · subst a; simp
    · simp [h]
  simp only [prob, finitePushforward, hp]
  rw [Summable.tsum_finsetSum (fun ω _ => hs ω)]
  simp [FiniteRealLaw.prob, FiniteRealLaw.expect, FiniteRealLaw.indicator, mul_ite]

/-- The full joint integer law is exactly a product of the one-coordinate laws. -/
theorem finitePushforward_iid [Fintype Ω] (μ : FiniteRealLaw Ω) (f : Ω → A) (d : Nat) :
    finitePushforward (μ.iid d) (fun tapes i => f (tapes i)) =
      (finitePushforward μ f).productPower d := by
  classical
  apply ext
  funext x
  rw [finitePushforward_weight]
  have heq : (fun tapes : Fin d → Ω => (fun i => f (tapes i)) = x) =
      (fun tapes => ∀ i, f (tapes i) = x i) := by
    funext tapes
    exact propext funext_iff
  rw [heq]
  simpa only [FiniteRealLaw.iid, productPower, finitePushforward_weight] using
    (FiniteRealLaw.prob_independent_all (fun _ : Fin d => μ) (fun i ω => f ω = x i))

theorem productPower_finitePushforward_prob [Fintype Ω] (μ : FiniteRealLaw Ω)
    (f : Ω → A) (d : Nat) (G : (Fin d → A) → Prop) :
    ((finitePushforward μ f).productPower d).prob G =
      (μ.iid d).prob (fun tapes => G (fun i => f (tapes i))) := by
  rw [← finitePushforward_iid, finitePushforward_prob]

end CountableRealLaw

namespace FiniteRealLaw
/-- Relabeling every complete outcome preserves the uniform experiment. -/
theorem uniform_prob_equiv {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (G : B → Prop) :
    (uniform A).prob (fun a => G (e a)) = (uniform B).prob G := by
  classical
  simp only [prob, expect, uniform, Fintype.card_congr e]
  exact e.sum_comp (fun b => (Fintype.card B : ℝ)⁻¹ * indicator G b)
end FiniteRealLaw

namespace InnerMatrixScheme
open FiniteRealLaw

theorem actualNoiseLaw_eq_finitePushforward (c : Config) : actualNoiseLaw c =
    CountableRealLaw.finitePushforward (uniform (NoiseTape c)) (sampleNoise c) := by
  apply CountableRealLaw.ext
  funext z
  rw [CountableRealLaw.finitePushforward_weight]
  exact actualNoiseWeight_exact c z

/-- Complete uniform tape vectors realize the independent integer product exactly. -/
theorem actualNoise_product_probability (c : Config) (d : Nat) (G : (Fin d → Int) → Prop) :
    ((actualNoiseLaw c).productPower d).prob G =
      (uniform (Fin d → NoiseTape c)).prob (fun tapes => G (fun i => sampleNoise c (tapes i))) := by
  rw [actualNoiseLaw_eq_finitePushforward, CountableRealLaw.productPower_finitePushforward_prob]
  conv_rhs => rw [uniform_pi]
  rfl

/-- No conditioning on a successful tape or idealized sampler is used. -/
theorem actualNoise_tapes_gaussian_event_error (c : Config) (hn : 16 ≤ c.n) (d : Nat)
    (G : (Fin d → Int) → Prop) :
    |(uniform (Fin d → NoiseTape c)).prob (fun tapes => G (fun i => sampleNoise c (tapes i))) -
      ((gaussianLaw c.n (by omega)).productPower d).prob G| ≤
        (d : ℝ) * ((2 : ℝ) ^ (4 * c.n))⁻¹ := by
  rw [← actualNoise_product_probability]
  exact actualNoise_product_gaussian_event_error c hn d G

attribute [local irreducible] sampleNoise Config.noiseWidth

/-- The exact number of noise coordinates in the original encryption program. -/
def Config.noiseDimension (c : Config) : Nat := c.m + c.k + 1

@[irreducible] noncomputable def errorIndexEquiv (c : Config) : Fin c.noiseDimension ≃ ErrorIndex c :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    simp only [ErrorIndex, Column, Fintype.card_fin, Fintype.card_sum, Fintype.card_unit]
    unfold Config.noiseDimension
    omega)

abbrev NoiseBundle (c : Config) :=
  (Fin c.m → NoiseTape c) × (Fin c.k → NoiseTape c) × NoiseTape c

/-- The distinguished scalar coordinate and both error blocks are all retained. -/
def noiseBundleEquiv (c : Config) : NoiseBundle c ≃ (ErrorIndex c → NoiseTape c) where
  toFun tapes := Sum.elim (fun _ => tapes.2.2) (Sum.elim tapes.1 tapes.2.1)
  invFun v := ((fun i => v (.inr (.inl i))), (fun i => v (.inr (.inr i))), v (.inl ()))
  left_inv tapes := rfl
  right_inv v := by
    funext i
    rcases i with u | (i | i)
    · cases u; rfl
    · rfl
    · rfl

noncomputable def noiseBundleFinEquiv (c : Config) :
    NoiseBundle c ≃ (Fin c.noiseDimension → NoiseTape c) :=
  (noiseBundleEquiv c).trans
    (Equiv.arrowCongr (errorIndexEquiv c).symm (Equiv.refl (NoiseTape c)))

noncomputable def errorTapeValues (c : Config) (tape : EncryptionTape c) :
    Fin c.noiseDimension → Int :=
  fun i => sampleNoise c (noiseBundleFinEquiv c tape.2 i)

noncomputable def errorTapeCoefficients (c : Config) (sk : SecretKey c) :
    Fin c.noiseDimension → ℝ := fun i => (errorCoefficient c sk (errorIndexEquiv c i) : ℝ)

theorem errorTapeValues_sample (c : Config) (tape : EncryptionTape c) :
    errorTapeValues c tape = fun i => sampleNoise c (noiseBundleFinEquiv c tape.2 i) := rfl

/-- The non-noise residue words disappear by marginalization, not conditioning. -/
theorem encryptionTape_noise_probability (c : Config) (G : (Fin c.noiseDimension → Int) → Prop) :
    (uniform (EncryptionTape c)).prob (fun tape => G (errorTapeValues c tape)) =
      (uniform (Fin c.noiseDimension → NoiseTape c)).prob
        (fun tapes => G (fun i => sampleNoise c (tapes i))) := by
  simp_rw [errorTapeValues_sample]
  rw [uniform_prod, prob_joint]
  have h : (fun _ => (uniform (NoiseBundle c)).prob
      (fun tapes => G (fun i => sampleNoise c (noiseBundleFinEquiv c tapes i)))) =
      (fun _ : ((Fin c.n → Fin c.residueWidth → Bool) × (Fin c.residueWidth → Bool) ×
        (Fin c.n → Fin c.residueWidth → Bool)) =>
      (uniform (NoiseBundle c)).prob
      (fun tapes => G (fun i => sampleNoise c (noiseBundleFinEquiv c tapes i)))) := rfl
  rw [h, expect_const]
  exact uniform_prob_equiv (noiseBundleFinEquiv c)
    (fun tapes => G (fun i => sampleNoise c (tapes i)))

theorem encryptionTape_product_probability (c : Config)
    (G : (Fin c.noiseDimension → Int) → Prop) :
    (uniform (EncryptionTape c)).prob (fun tape => G (errorTapeValues c tape)) =
      ((actualNoiseLaw c).productPower c.noiseDimension).prob G := by
  rw [encryptionTape_noise_probability, actualNoise_product_probability]

/-- Exact whole-program error-vector comparison with the independent Gaussian. -/
theorem encryptionTape_gaussian_event_error (c : Config) (hn : 16 ≤ c.n)
    (G : (Fin c.noiseDimension → Int) → Prop) :
    |(uniform (EncryptionTape c)).prob (fun tape => G (errorTapeValues c tape)) -
      ((gaussianLaw c.n (by omega)).productPower c.noiseDimension).prob G| ≤
        (c.noiseDimension : ℝ) * ((2 : ℝ) ^ (4 * c.n))⁻¹ := by
  rw [encryptionTape_product_probability]
  exact actualNoise_product_gaussian_event_error c hn c.noiseDimension G

theorem errorInteger_real_eq_fin_sum (c : Config) (sk : SecretKey c) (tape : EncryptionTape c) :
    (errorInteger c sk tape : ℝ) =
      ∑ i, errorTapeCoefficients c sk i * (errorTapeValues c tape i : ℝ) := by
  have he := (errorIndexEquiv c).sum_comp
    (fun j => (errorCoefficient c sk j : ℝ) * (sampleNoise c (noiseBundleEquiv c tape.2 j) : ℝ))
  change _ = ∑ i, (errorCoefficient c sk (errorIndexEquiv c i) : ℝ) *
    (sampleNoise c (noiseBundleEquiv c tape.2 (errorIndexEquiv c i)) : ℝ)
  rw [he]
  have hb (tapes : NoiseBundle c) (i : ErrorIndex c) :
      noiseBundleEquiv c tapes i =
        Sum.elim (fun _ => tapes.2.2) (Sum.elim tapes.1 tapes.2.1) i := rfl
  simp only [errorInteger, errorCoefficient, secretIntegerVector, hb, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_one, Int.cast_neg,
    Int.cast_ite, Int.cast_zero, one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

theorem errorTapeCoefficients_normSq_le (c : Config) (pk : PublicKey c) (sk : SecretKey c)
    (hk : ValidKey c pk sk) (hz : KEWitnessEncoding.normSq sk.2 ≤ (c.radius : Int) ^ 2) :
    (∑ i, errorTapeCoefficients c sk i ^ 2) ≤ 1 + (c.K0 : ℝ) := by
  rw [show (∑ i, errorTapeCoefficients c sk i ^ 2) =
      ∑ j, (errorCoefficient c sk j : ℝ) ^ 2 from
        (errorIndexEquiv c).sum_comp (fun j => (errorCoefficient c sk j : ℝ) ^ 2)]
  exact errorCoefficient_real_normSq_le c pk sk hk hz

theorem errorInteger_gaussian_event_error (c : Config) (hn : 16 ≤ c.n) (sk : SecretKey c)
    (G : ℝ → Prop) :
    |(uniform (EncryptionTape c)).prob (fun tape => G (errorInteger c sk tape : ℝ)) -
      ((gaussianLaw c.n (by omega)).productPower c.noiseDimension).prob
        (fun x => G (∑ i, errorTapeCoefficients c sk i * (x i : ℝ)))| ≤
        (c.noiseDimension : ℝ) * ((2 : ℝ) ^ (4 * c.n))⁻¹ := by
  simp_rw [errorInteger_real_eq_fin_sum]
  exact encryptionTape_gaussian_event_error c hn
    (fun x => G (∑ i, errorTapeCoefficients c sk i * (x i : ℝ)))

end InnerMatrixScheme
end NuSeal
