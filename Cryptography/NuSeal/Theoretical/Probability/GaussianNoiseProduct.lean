import Theoretical.Probability.GaussianTableApproxEvents
import MathlibImports

/-! # Countably summable independent real laws and Gaussian product comparison

The independent product laws below have actual nonnegative real masses, proved
summability and total mass one. Tensorization of total variation is proved from
these masses, rather than assumed as a statistical interface.
-/
namespace NuSeal
open scoped BigOperators

/-- A real probability mass function, with summability included explicitly. -/
structure CountableRealLaw (A : Type*) where
  weight : A → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  summable : Summable weight
  total : (∑' a, weight a) = 1

namespace CountableRealLaw
variable {A B : Type*}

noncomputable def expect (μ : CountableRealLaw A) (f : A → ℝ) : ℝ :=
  ∑' a, μ.weight a * f a

noncomputable def prob (μ : CountableRealLaw A) (G : A → Prop) : ℝ := by
  classical
  exact ∑' a, if G a then μ.weight a else 0

noncomputable def totalVariation (μ ν : CountableRealLaw A) : ℝ :=
  (∑' a, |μ.weight a - ν.weight a|) / 2

theorem eventWeight_summable (μ : CountableRealLaw A) (G : A → Prop) [DecidablePred G] :
    Summable (fun a => if G a then μ.weight a else 0) := by
  apply (μ.summable.indicator {a | G a}).congr
  intro a
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

theorem prob_nonneg (μ : CountableRealLaw A) (G : A → Prop) : 0 ≤ μ.prob G := by
  classical
  exact tsum_nonneg fun a => by split_ifs <;> simp [μ.nonneg]

theorem prob_le_one (μ : CountableRealLaw A) (G : A → Prop) : μ.prob G ≤ 1 := by
  classical
  rw [← μ.total]
  exact Summable.tsum_le_tsum (fun a => by split_ifs <;> simp [μ.nonneg])
    (μ.eventWeight_summable G) μ.summable

theorem prob_sub_le_totalVariation (μ ν : CountableRealLaw A) (G : A → Prop) :
    |μ.prob G - ν.prob G| ≤ μ.totalVariation ν := by
  classical
  let d : A → ℝ := fun a => μ.weight a - ν.weight a
  have hd : Summable d := μ.summable.sub ν.summable
  have hzero : (∑' a, d a) = 0 := by
    rw [show d = fun a => μ.weight a - ν.weight a from rfl,
      μ.summable.tsum_sub ν.summable, μ.total, ν.total, sub_self]
  have hde : Summable (fun a => if G a then d a else 0) := by
    apply (hd.indicator {a | G a}).congr
    intro a
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have heq : μ.prob G - ν.prob G = ∑' a, if G a then d a else 0 := by
    unfold prob
    rw [← (μ.eventWeight_summable G).tsum_sub (ν.eventWeight_summable G)]
    apply tsum_congr
    intro a
    split_ifs <;> simp [d]
  rw [heq]
  have hup : (∑' a, if G a then d a else 0) ≤ (∑' a, |d a|) / 2 := by
    have hp : ∀ a, (if G a then d a else 0) ≤ (|d a| + d a) / 2 := by
      intro a
      have ha := le_abs_self (d a)
      have hb := neg_le_abs (d a)
      dsimp [d] at ha hb ⊢
      split_ifs <;> linarith only [ha, hb]
    have h := Summable.tsum_le_tsum hp hde ((hd.abs.add hd).div_const 2)
    rw [tsum_div_const, hd.abs.tsum_add hd, hzero, add_zero] at h
    exact h
  have hlo : -(∑' a, if G a then d a else 0) ≤ (∑' a, |d a|) / 2 := by
    have hp : ∀ a, -(if G a then d a else 0) ≤ (|d a| - d a) / 2 := by
      intro a
      have ha := le_abs_self (d a)
      have hb := neg_le_abs (d a)
      dsimp [d] at ha hb ⊢
      split_ifs <;> linarith only [ha, hb]
    have h := Summable.tsum_le_tsum hp hde.neg ((hd.abs.sub hd).div_const 2)
    rw [tsum_neg, tsum_div_const, hd.abs.tsum_sub hd, hzero, sub_zero] at h
    exact h
  change |∑' a, if G a then d a else 0| ≤ (∑' a, |d a|) / 2
  exact abs_le.mpr ⟨by linarith only [hlo], hup⟩

/-- Absolute convergence permits multiplying two real series. -/
theorem summable_mul_pair {f : A → ℝ} {g : B → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable (fun ab : A × B => f ab.1 * g ab.2) :=
  summable_mul_of_summable_norm (by simpa only [Real.norm_eq_abs] using hf.abs)
    (by simpa only [Real.norm_eq_abs] using hg.abs)

theorem tsum_mul_pair {f : A → ℝ} {g : B → ℝ} (hf : Summable f) (hg : Summable g) :
    (∑' ab : A × B, f ab.1 * g ab.2) = (∑' a, f a) * (∑' b, g b) :=
  (tsum_mul_tsum_of_summable_norm (by simpa only [Real.norm_eq_abs] using hf.abs)
    (by simpa only [Real.norm_eq_abs] using hg.abs)).symm

noncomputable def prod (μ : CountableRealLaw A) (ν : CountableRealLaw B) :
    CountableRealLaw (A × B) where
  weight ab := μ.weight ab.1 * ν.weight ab.2
  nonneg ab := mul_nonneg (μ.nonneg ab.1) (ν.nonneg ab.2)
  summable := summable_mul_pair μ.summable ν.summable
  total := by rw [tsum_mul_pair μ.summable ν.summable, μ.total, ν.total, one_mul]

/-- Tensorization follows by adding and subtracting the intermediate product. -/
theorem totalVariation_prod_le (μ μ' : CountableRealLaw A) (ν ν' : CountableRealLaw B) :
    (μ.prod ν).totalVariation (μ'.prod ν') ≤ μ.totalVariation μ' + ν.totalVariation ν' := by
  have hd := ((μ.prod ν).summable.sub (μ'.prod ν').summable).abs
  have hleft := summable_mul_pair (μ.summable.sub μ'.summable).abs ν.summable
  have hright := summable_mul_pair μ'.summable (ν.summable.sub ν'.summable).abs
  have hp : ∀ ab : A × B,
      |μ.weight ab.1 * ν.weight ab.2 - μ'.weight ab.1 * ν'.weight ab.2| ≤
      |μ.weight ab.1 - μ'.weight ab.1| * ν.weight ab.2 +
        μ'.weight ab.1 * |ν.weight ab.2 - ν'.weight ab.2| := by
    intro ab
    calc
      _ = |(μ.weight ab.1 - μ'.weight ab.1) * ν.weight ab.2 +
          μ'.weight ab.1 * (ν.weight ab.2 - ν'.weight ab.2)| := by congr 1; ring
      _ ≤ |(μ.weight ab.1 - μ'.weight ab.1) * ν.weight ab.2| +
          |μ'.weight ab.1 * (ν.weight ab.2 - ν'.weight ab.2)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (ν.nonneg _),
        abs_of_nonneg (μ'.nonneg _)]
  have h := Summable.tsum_le_tsum hp hd (hleft.add hright)
  rw [hleft.tsum_add hright, tsum_mul_pair (μ.summable.sub μ'.summable).abs ν.summable,
    tsum_mul_pair μ'.summable (ν.summable.sub ν'.summable).abs, ν.total, μ'.total,
    mul_one, one_mul] at h
  dsimp [totalVariation, prod] at *
  linarith only [h]

/-- Finite products of absolutely convergent series remain summable. -/
theorem summable_fin_product (d : Nat) (f : Fin d → A → ℝ)
    (hf : ∀ i, Summable (f i)) : Summable (fun x : Fin d → A => ∏ i, f i (x i)) := by
  classical
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    have hs := summable_mul_pair (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))
    apply (Fin.consEquiv (fun _ : Fin (d + 1) => A)).summable_iff.mp
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv] using hs

theorem tsum_fin_product (d : Nat) (f : Fin d → A → ℝ)
    (hf : ∀ i, Summable (f i)) :
    (∑' x : Fin d → A, ∏ i, f i (x i)) = ∏ i, ∑' a, f i a := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => A)).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
      Fin.cons_succ]
    rw [tsum_mul_pair (hf 0) (summable_fin_product d _ (fun i => hf i.succ)),
      ih _ (fun i => hf i.succ)]

/-- Independent identically distributed coordinates on an actual finite vector. -/
noncomputable def productPower (μ : CountableRealLaw A) (d : Nat) :
    CountableRealLaw (Fin d → A) where
  weight x := ∏ i, μ.weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ => μ.nonneg (x i)
  summable := summable_fin_product d _ (fun _ => μ.summable)
  total := by rw [tsum_fin_product d _ (fun _ => μ.summable)]; simp [μ.total]

theorem productPower_summable_mul_factor (μ : CountableRealLaw A) (d : Nat)
    (f : Fin d → A → ℝ) (hf : ∀ i, Summable (fun a => μ.weight a * f i a)) :
    Summable (fun x => (μ.productPower d).weight x * ∏ i, f i (x i)) := by
  simpa only [productPower, ← Finset.prod_mul_distrib] using
    summable_fin_product d (fun i a => μ.weight a * f i a) hf

theorem productPower_expect_mul_factor (μ : CountableRealLaw A) (d : Nat)
    (f : Fin d → A → ℝ) (hf : ∀ i, Summable (fun a => μ.weight a * f i a)) :
    (μ.productPower d).expect (fun x => ∏ i, f i (x i)) = ∏ i, μ.expect (f i) := by
  simpa only [expect, productPower, ← Finset.prod_mul_distrib] using
    tsum_fin_product d (fun i a => μ.weight a * f i a) hf

/-- The error is additive in the actual number of independent coordinates. -/
theorem productPower_totalVariation_le (μ ν : CountableRealLaw A) (d : Nat) :
    (μ.productPower d).totalVariation (ν.productPower d) ≤ (d : ℝ) * μ.totalVariation ν := by
  classical
  induction d with
  | zero => simp [totalVariation, productPower]
  | succ d ih =>
    have heq : (μ.productPower (d + 1)).totalVariation (ν.productPower (d + 1)) =
        (μ.prod (μ.productPower d)).totalVariation (ν.prod (ν.productPower d)) := by
      unfold totalVariation
      rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => A)).tsum_eq]
      simp [productPower, prod, Fin.prod_univ_succ, Fin.consEquiv]
    rw [heq]
    have h := totalVariation_prod_le μ ν (μ.productPower d) (ν.productPower d)
    push_cast
    nlinarith only [h, ih]

/-- All events, including events defined by a decoder, inherit this bound. -/
theorem productPower_event_error (μ ν : CountableRealLaw A) (d : Nat) (G : (Fin d → A) → Prop) :
    |(μ.productPower d).prob G - (ν.productPower d).prob G| ≤
      (d : ℝ) * μ.totalVariation ν :=
  ((μ.productPower d).prob_sub_le_totalVariation (ν.productPower d) G).trans
    (productPower_totalVariation_le μ ν d)

end CountableRealLaw
namespace InnerMatrixScheme

noncomputable def actualNoiseLaw (c : Config) : CountableRealLaw Int where
  weight := actualNoiseWeight c
  nonneg := actualNoiseWeight_nonneg c
  summable := actualNoiseWeight_summable c
  total := actualNoiseWeight_total c

noncomputable def gaussianLaw (n : Nat) (hn : 0 < n) : CountableRealLaw Int where
  weight := idealGaussianWeight n
  nonneg := idealGaussianWeight_nonneg n hn
  summable := idealGaussianWeight_summable n hn
  total := idealGaussianWeight_total_nat n hn

theorem actualNoise_product_gaussian_totalVariation_le (c : Config) (hn : 16 ≤ c.n) (d : Nat) :
    ((actualNoiseLaw c).productPower d).totalVariation
      ((gaussianLaw c.n (by omega)).productPower d) ≤
        (d : ℝ) * ((2 : ℝ) ^ (4 * c.n))⁻¹ := by
  exact (CountableRealLaw.productPower_totalVariation_le _ _ d).trans
    (mul_le_mul_of_nonneg_left (actualNoiseWeight_gaussian_totalVariation_le c hn) (by positivity))

theorem actualNoise_product_gaussian_event_error (c : Config) (hn : 16 ≤ c.n) (d : Nat)
    (G : (Fin d → Int) → Prop) :
    |((actualNoiseLaw c).productPower d).prob G -
      ((gaussianLaw c.n (by omega)).productPower d).prob G| ≤
        (d : ℝ) * ((2 : ℝ) ^ (4 * c.n))⁻¹ :=
  (CountableRealLaw.prob_sub_le_totalVariation _ _ G).trans
    (actualNoise_product_gaussian_totalVariation_le c hn d)

end InnerMatrixScheme
end NuSeal
