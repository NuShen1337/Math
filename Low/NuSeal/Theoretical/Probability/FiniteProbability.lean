import Theoretical.Transfer.ProbabilityBounds
import MathlibImports

open scoped BigOperators

namespace NuSeal

/-- A probability law on a finite domain, with arbitrary real (not just rational)
weights. In particular the interface does not restrict finite quantum output laws
to rational Born probabilities. -/
structure FiniteRealLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

namespace FiniteRealLaw

variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

/-- Expectation of a real-valued function under the full law. -/
noncomputable def expect (μ : FiniteRealLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, μ.weight ω * f ω

/-- An event need not be algorithmically decidable. Classical decidability here is
only for its mathematical indicator; no reduction is given an event oracle. -/
noncomputable def indicator (G : Ω → Prop) (ω : Ω) : ℝ := by
  classical
  exact if G ω then 1 else 0

/-- Probability is expectation of an event indicator. -/
noncomputable def prob (μ : FiniteRealLaw Ω) (G : Ω → Prop) : ℝ :=
  μ.expect (indicator G)

omit [Fintype Ω] in
@[simp] theorem indicator_of_true {G : Ω → Prop} {ω : Ω} (h : G ω) :
    indicator G ω = 1 := by
  simp [indicator, h]

omit [Fintype Ω] in
@[simp] theorem indicator_of_false {G : Ω → Prop} {ω : Ω} (h : ¬ G ω) :
    indicator G ω = 0 := by
  simp [indicator, h]

omit [Fintype Ω] in
theorem indicator_nonneg (G : Ω → Prop) (ω : Ω) : 0 ≤ indicator G ω := by
  classical
  simp only [indicator]
  split <;> norm_num

omit [Fintype Ω] in
theorem indicator_le_one (G : Ω → Prop) (ω : Ω) : indicator G ω ≤ 1 := by
  classical
  simp only [indicator]
  split <;> norm_num

omit [Fintype Ω] in
theorem indicator_compl (G : Ω → Prop) (ω : Ω) :
    indicator (fun ω => ¬ G ω) ω = 1 - indicator G ω := by
  classical
  by_cases h : G ω <;> simp [indicator, h]

theorem expect_congr (μ : FiniteRealLaw Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω = g ω) : μ.expect f = μ.expect g := by
  simp only [expect, h]

@[simp] theorem expect_const (μ : FiniteRealLaw Ω) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  simp only [expect, ← Finset.sum_mul, μ.total, one_mul]

theorem expect_add (μ : FiniteRealLaw Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (μ : FiniteRealLaw Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω - g ω) = μ.expect f - μ.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_const (μ : FiniteRealLaw Ω) (f : Ω → ℝ) (c : ℝ) :
    μ.expect (fun ω => f ω * c) = μ.expect f * c := by
  simp only [expect, ← mul_assoc, ← Finset.sum_mul]

theorem expect_const_mul (μ : FiniteRealLaw Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  simp only [expect, mul_left_comm _ c, ← Finset.mul_sum]

theorem expect_mono (μ : FiniteRealLaw Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : μ.expect f ≤ μ.expect g := by
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem expect_nonneg (μ : FiniteRealLaw Ω) {f : Ω → ℝ}
    (h : ∀ ω, 0 ≤ f ω) : 0 ≤ μ.expect f := by
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (h ω)

theorem expect_le_const (μ : FiniteRealLaw Ω) {f : Ω → ℝ} {c : ℝ}
    (h : ∀ ω, f ω ≤ c) : μ.expect f ≤ c := by
  simpa using μ.expect_mono h

theorem prob_nonneg (μ : FiniteRealLaw Ω) (G : Ω → Prop) : 0 ≤ μ.prob G :=
  μ.expect_nonneg (indicator_nonneg G)

theorem prob_le_one (μ : FiniteRealLaw Ω) (G : Ω → Prop) : μ.prob G ≤ 1 :=
  μ.expect_le_const (indicator_le_one G)

theorem prob_mono (μ : FiniteRealLaw Ω) {G H : Ω → Prop}
    (h : ∀ ω, G ω → H ω) : μ.prob G ≤ μ.prob H := by
  apply μ.expect_mono
  intro ω
  by_cases hg : G ω
  · simp only [indicator_of_true hg, indicator_of_true (h ω hg), le_refl]
  · simpa only [indicator_of_false hg] using indicator_nonneg H ω

theorem prob_compl (μ : FiniteRealLaw Ω) (G : Ω → Prop) :
    μ.prob (fun ω => ¬ G ω) = 1 - μ.prob G := by
  calc
    μ.prob (fun ω => ¬ G ω) = μ.expect (fun ω => 1 - indicator G ω) :=
      μ.expect_congr (indicator_compl G)
    _ = 1 - μ.prob G := by rw [expect_sub, expect_const]; rfl

/-- Monotonicity only needs the law's actual support. Impossible outputs impose
no requirements on a concrete reconstruction algorithm. -/
theorem expect_mono_on_support (μ : FiniteRealLaw Ω) {f g : Ω → ℝ}
    (h : ∀ ω, 0 < μ.weight ω → f ω ≤ g ω) : μ.expect f ≤ μ.expect g := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases hw : μ.weight ω = 0
  · simp [hw]
  · have hpos : 0 < μ.weight ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hw)
    exact mul_le_mul_of_nonneg_left (h ω hpos) (μ.nonneg ω)

theorem prob_mono_on_support (μ : FiniteRealLaw Ω) {G H : Ω → Prop}
    (h : ∀ ω, 0 < μ.weight ω → G ω → H ω) : μ.prob G ≤ μ.prob H := by
  apply μ.expect_mono_on_support
  intro ω hpos
  by_cases hG : G ω
  · simp [hG, h ω hpos hG]
  · simpa [hG] using indicator_nonneg H ω

/-- P1 for finite mixtures: pointwise test differences survive averaging with
exactly their weighted error, without any independence requirement. -/
theorem expect_abs_sub_le (μ : FiniteRealLaw Ω) (f g error : Ω → ℝ)
    (h : ∀ ω, |f ω - g ω| ≤ error ω) :
    |μ.expect f - μ.expect g| ≤ μ.expect error := by
  rw [← expect_sub]
  unfold expect
  calc
    |∑ ω, μ.weight ω * (f ω - g ω)| ≤
        ∑ ω, |μ.weight ω * (f ω - g ω)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω, μ.weight ω * |f ω - g ω| := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [abs_mul, abs_of_nonneg (μ.nonneg ω)]
    _ ≤ ∑ ω, μ.weight ω * error ω :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem expect_abs_sub_le_const (μ : FiniteRealLaw Ω) (f g : Ω → ℝ) (error : ℝ)
    (h : ∀ ω, |f ω - g ω| ≤ error) :
    |μ.expect f - μ.expect g| ≤ error := by
  simpa using μ.expect_abs_sub_le f g (fun _ => error) h

/-- Acceptance probability of a Boolean test interface. Its computability,
public-input access and resource bound must be proved for a concrete program.
This definition does not provide a decision procedure for a semantic good event. -/
noncomputable def testAcceptance (μ : FiniteRealLaw Ω) (test : Ω → Bool) : ℝ :=
  μ.prob (fun ω => test ω = true)

/-- Signed IND advantage from two actual finite output laws. -/
noncomputable def signedAdvantage (μ₀ μ₁ : FiniteRealLaw Ω) (test : Ω → Bool) : ℝ :=
  (μ₁.testAcceptance test - μ₀.testAcceptance test) / 2

theorem signedAdvantage_bounds (μ₀ μ₁ : FiniteRealLaw Ω) (test : Ω → Bool) :
    -(1 / 2 : ℝ) ≤ signedAdvantage μ₀ μ₁ test ∧
      signedAdvantage μ₀ μ₁ test ≤ 1 / 2 := by
  have h₀ := μ₀.prob_nonneg (fun ω => test ω = true)
  have h₁ := μ₁.prob_nonneg (fun ω => test ω = true)
  have h₀' := μ₀.prob_le_one (fun ω => test ω = true)
  have h₁' := μ₁.prob_le_one (fun ω => test ω = true)
  unfold signedAdvantage testAcceptance
  constructor <;> linarith

/-- Pushforward keeps every outcome, including explicit failure outcomes.
There is no rejection, conditioning, or division by a success probability. -/
noncomputable def map (μ : FiniteRealLaw A) (f : A → B) : FiniteRealLaw B := by
  classical
  refine ⟨fun b => ∑ a, if f a = b then μ.weight a else 0, ?_, ?_⟩
  · intro b
    exact Finset.sum_nonneg fun a _ => by split <;> simp_all [μ.nonneg]
  · rw [Finset.sum_comm]
    simpa using μ.total

/-- The defining identity of pushforward, for arbitrary real-valued tests. -/
theorem expect_map (μ : FiniteRealLaw A) (f : A → B) (test : B → ℝ) :
    (μ.map f).expect test = μ.expect (fun a => test (f a)) := by
  classical
  unfold expect map
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul]
  simp

theorem prob_map (μ : FiniteRealLaw A) (f : A → B) (G : B → Prop) :
    (μ.map f).prob G = μ.prob (fun a => G (f a)) := by
  rw [prob, expect_map]
  rfl

/-- Sequential sampling: draw `a` from μ, then `b` from a law selected by `a`.
The second law can depend arbitrarily on `a`; this is not an independence
assumption. -/
noncomputable def joint (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B) :
    FiniteRealLaw (A × B) where
  weight ab := μ.weight ab.1 * (K ab.1).weight ab.2
  nonneg ab := mul_nonneg (μ.nonneg ab.1) ((K ab.1).nonneg ab.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, fun a => (K a).total, mul_one, μ.total]

@[simp] theorem joint_weight (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B)
    (a : A) (b : B) :
    (μ.joint K).weight (a, b) = μ.weight a * (K a).weight b := rfl

/-- The finite tower identity for the actual dependent joint context. -/
theorem expect_joint (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B)
    (test : A × B → ℝ) :
    (μ.joint K).expect test = μ.expect (fun a => (K a).expect (fun b => test (a, b))) := by
  simp only [expect, joint]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, mul_assoc]

theorem prob_joint (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B)
    (G : A × B → Prop) :
    (μ.joint K).prob G = μ.expect (fun a => (K a).prob (fun b => G (a, b))) := by
  rw [prob, expect_joint]
  rfl

theorem joint_first_marginal (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B)
    (G : A → Prop) :
    (μ.joint K).prob (fun ab => G ab.1) = μ.prob G := by
  rw [prob_joint]
  unfold prob
  apply μ.expect_congr
  intro a
  change (K a).expect (fun _ => indicator G a) = indicator G a
  exact (K a).expect_const _

/-- An explicit pointwise indicator lower bound gives the good-event success
bound. No independence of the good event and subsequent success is assumed. -/
theorem good_event_expectation_lower_bound (μ : FiniteRealLaw Ω)
    (G : Ω → Prop) (success : Ω → ℝ) (rate : ℝ)
    (h_nonneg : ∀ ω, 0 ≤ success ω)
    (h_good : ∀ ω, G ω → rate ≤ success ω) :
    μ.prob G * rate ≤ μ.expect success := by
  have hpoint : ∀ ω, indicator G ω * rate ≤ success ω := by
    intro ω
    by_cases h : G ω
    · simpa [h] using h_good ω h
    · simpa [h] using h_nonneg ω
  simpa only [expect_mul_const, prob] using μ.expect_mono hpoint

/-- P3 on a conditional output kernel, rather than an assumed scalar success
probability. All randomness is accounted for by the normalized joint law. -/
theorem good_event_probability_lower_bound (μ : FiniteRealLaw A)
    (K : A → FiniteRealLaw B) (G : A → Prop) (success : A × B → Prop) (ν : ℝ)
    (h_good : ∀ a, G a → 1 - ν ≤ (K a).prob (fun b => success (a, b))) :
    μ.prob G * (1 - ν) ≤ (μ.joint K).prob success := by
  rw [prob_joint]
  exact μ.good_event_expectation_lower_bound G _ _
    (fun a => (K a).prob_nonneg _) h_good

/-- P4: a single global bad-event charge, even for correlated tests. -/
theorem bad_event_loss (μ : FiniteRealLaw Ω) (bad : Ω → Prop) (f : Ω → ℝ) (ν : ℝ)
    (h_upper : ∀ ω, f ω ≤ 1) (h_bad : μ.prob bad ≤ ν) :
    μ.expect f - ν ≤ μ.expect (fun ω => f ω * indicator (fun ω => ¬ bad ω) ω) := by
  have hpoint : ∀ ω, f ω - indicator bad ω ≤
      f ω * indicator (fun ω => ¬ bad ω) ω := by
    intro ω
    by_cases h : bad ω
    · simp only [indicator, ite_eq_left h, ite_eq_right (not_not.mpr h), mul_zero]
      linarith [h_upper ω]
    · simp [indicator, h]
  have h := μ.expect_mono hpoint
  rw [expect_sub] at h
  change μ.expect f - μ.prob bad ≤ _ at h
  linarith

/-- The pointwise upper bound behind good-key extraction. Negative signed
advantages remain allowed; only the upper bound `a ≤ 1/2` is used. -/
theorem advantage_indicator_bound (a β : ℝ) (ha : a ≤ 1 / 2) :
    a ≤ (1 / 2 : ℝ) * indicator (fun x : ℝ => β / 2 ≤ x) a +
      (β / 2) * indicator (fun x : ℝ => ¬ β / 2 ≤ x) a := by
  by_cases h : β / 2 ≤ a
  · simpa [indicator, h] using ha
  · simpa [indicator, h] using le_of_lt (lt_of_not_ge h)

/-- P9 with the mean and good-key mass both computed from the same full law.
The scalar arithmetic lemma is used only after proving its mean premise by
integrating the pointwise indicator bound. -/
theorem good_key_mass_from_expectation (μ : FiniteRealLaw Ω) (a : Ω → ℝ) (β : ℝ)
    (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (h_upper : ∀ ω, a ω ≤ 1 / 2) (h_mean : β ≤ μ.expect a) :
    β / (1 - β) ≤ μ.prob (fun ω => β / 2 ≤ a ω) ∧
      β ≤ μ.prob (fun ω => β / 2 ≤ a ω) := by
  let G : Ω → Prop := fun ω => β / 2 ≤ a ω
  have hpoint : ∀ ω, a ω ≤ (1 / 2 : ℝ) * indicator G ω +
      (β / 2) * indicator (fun ω => ¬ G ω) ω := by
    intro ω
    exact advantage_indicator_bound (a ω) β (h_upper ω)
  have h := μ.expect_mono hpoint
  rw [expect_add, expect_const_mul, expect_const_mul] at h
  change μ.expect a ≤ (1 / 2 : ℝ) * μ.prob G +
    (β / 2) * μ.prob (fun ω => ¬ G ω) at h
  rw [prob_compl] at h
  apply NuSeal.good_key_mass β (μ.prob G) hβ hβhalf
  nlinarith

/-- Good-key mass for advantage defined by two actual output laws and an
executable Boolean test. Its pointwise `1/2` upper bound is proved from
normalization, rather than supplied as an independent premise. -/
theorem good_key_mass_of_signedAdvantage (μ : FiniteRealLaw Ω)
    (Law₀ Law₁ : Ω → FiniteRealLaw A) (test : Ω → A → Bool) (β : ℝ)
    (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (h_mean : β ≤ μ.expect (fun ω => signedAdvantage (Law₀ ω) (Law₁ ω) (test ω))) :
    β / (1 - β) ≤ μ.prob (fun ω =>
      β / 2 ≤ signedAdvantage (Law₀ ω) (Law₁ ω) (test ω)) ∧
      β ≤ μ.prob (fun ω => β / 2 ≤ signedAdvantage (Law₀ ω) (Law₁ ω) (test ω)) := by
  exact μ.good_key_mass_from_expectation _ β hβ hβhalf
    (fun ω => (signedAdvantage_bounds (Law₀ ω) (Law₁ ω) (test ω)).2) h_mean

/-- Finite union bound proved pointwise; the events need not be independent. -/
theorem prob_exists_le_sum {I : Type*} [Fintype I] (μ : FiniteRealLaw Ω)
    (G : I → Ω → Prop) :
    μ.prob (fun ω => ∃ i, G i ω) ≤ ∑ i, μ.prob (G i) := by
  classical
  have hpoint : ∀ ω, indicator (fun ω => ∃ i, G i ω) ω ≤
      ∑ i, indicator (G i) ω := by
    intro ω
    by_cases h : ∃ i, G i ω
    · obtain ⟨i, hi⟩ := h
      rw [indicator_of_true ⟨i, hi⟩]
      exact le_trans (by simp [hi])
        (Finset.single_le_sum (fun j _ => indicator_nonneg (G j) ω) (Finset.mem_univ i))
    · rw [indicator_of_false (G := fun ω => ∃ i, G i ω) h]
      exact Finset.sum_nonneg fun i _ => indicator_nonneg (G i) ω
  have h := μ.expect_mono hpoint
  change μ.prob _ ≤ _ at h
  calc
    μ.prob (fun ω => ∃ i, G i ω) ≤ μ.expect (fun ω => ∑ i, indicator (G i) ω) := h
    _ = ∑ i, μ.prob (G i) := by
      simp only [expect, prob, Finset.mul_sum]
      exact Finset.sum_comm

/-- An explicitly independent product law. This construction is used only for
fresh repeated experiments after a context has been fixed. It does not assert
that samples sharing a random context are unconditionally independent. -/
noncomputable def independent {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → FiniteRealLaw Ω) : FiniteRealLaw (I → Ω) where
  weight xs := ∏ i, (K i).weight (xs i)
  nonneg xs := Finset.prod_nonneg fun i _ => (K i).nonneg (xs i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [fun i => (K i).total, Finset.prod_const_one]

/-- Products of tests factor under the explicitly constructed product law. -/
theorem expect_independent_prod {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → FiniteRealLaw Ω) (test : I → Ω → ℝ) :
    (independent K).expect (fun xs => ∏ i, test i (xs i)) =
      ∏ i, (K i).expect (test i) := by
  simp only [expect, independent, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (K i).weight x * test i x)).symm

omit [Fintype Ω] in
/-- An intersection indicator is the product of its coordinate indicators. -/
theorem indicator_forall_eq_prod {I : Type*} [Fintype I]
    (G : I → Ω → Prop) (xs : I → Ω) :
    indicator (fun xs => ∀ i, G i (xs i)) xs = ∏ i, indicator (G i) (xs i) := by
  classical
  by_cases h : ∀ i, G i (xs i)
  · simp [indicator, h]
  · rw [indicator_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_false hi)

/-- Finite event factorization, with independence furnished by construction. -/
theorem prob_independent_all {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → FiniteRealLaw Ω) (G : I → Ω → Prop) :
    (independent K).prob (fun xs => ∀ i, G i (xs i)) = ∏ i, (K i).prob (G i) := by
  calc
    (independent K).prob (fun xs => ∀ i, G i (xs i)) =
        (independent K).expect (fun xs => ∏ i, indicator (G i) (xs i)) :=
      (independent K).expect_congr (indicator_forall_eq_prod G)
    _ = ∏ i, (K i).prob (G i) := expect_independent_prod K (fun i => indicator (G i))

/-- All-failure factorization for fresh, independent, possibly non-identical
trials at one fixed context. -/
theorem independent_all_failure {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → FiniteRealLaw Ω) (Success : I → Ω → Prop) :
    (independent K).prob (fun xs => ∀ i, ¬ Success i (xs i)) =
      ∏ i, (1 - (K i).prob (Success i)) := by
  rw [prob_independent_all K (fun i ω => ¬ Success i ω)]
  simp only [prob_compl]

/-- Fixed-context IID repetition. This constructor deliberately takes one law,
not a random context whose shared randomness could correlate the trials. -/
noncomputable def iid (μ : FiniteRealLaw Ω) (n : ℕ) : FiniteRealLaw (Fin n → Ω) :=
  independent (fun _ : Fin n => μ)

theorem iid_all_failure (μ : FiniteRealLaw Ω) (n : ℕ) (Success : Ω → Prop) :
    (μ.iid n).prob (fun xs => ∀ i, ¬ Success (xs i)) = (1 - μ.prob Success) ^ n := by
  unfold iid
  rw [independent_all_failure]
  simp

/-- Exact amplification identity before any analytic exponential bound. -/
theorem iid_any_success (μ : FiniteRealLaw Ω) (n : ℕ) (Success : Ω → Prop) :
    (μ.iid n).prob (fun xs => ∃ i, Success (xs i)) = 1 - (1 - μ.prob Success) ^ n := by
  classical
  have hevent : (fun xs : Fin n → Ω => ∃ i, Success (xs i)) =
      (fun xs => ¬ ∀ i, ¬ Success (xs i)) := by
    funext xs
    simp
  rw [hevent, prob_compl, iid_all_failure]

/-- If trials share one random context, factorization holds conditionally and
must then be averaged over that context. This gives an expectation of powers,
not the power of an unconditional failure probability. -/
theorem conditional_iid_all_failure (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B)
    (n : ℕ) (Success : A → B → Prop) :
    (μ.joint (fun a => (K a).iid n)).prob
        (fun outcome => ∀ i, ¬ Success outcome.1 (outcome.2 i)) =
      μ.expect (fun a => (1 - (K a).prob (Success a)) ^ n) := by
  rw [prob_joint]
  apply μ.expect_congr
  intro a
  exact iid_all_failure (K a) n (Success a)

/-- A full honest random tape is uniform. Unused random slots and tapes leading
to failure are still members of this domain. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteRealLaw Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card Ω))
    simp [Finset.sum_const, hn]

/-- The actual public law is the pushforward of the total KeyGen program on its
whole random tape space. An explicit failure value, if present in `Pub`, is
retained. -/
noncomputable def actualKeyLaw {Tape Pub Sec : Type*}
    [Fintype Tape] [Nonempty Tape] [Fintype Pub]
    (keyGen : Tape → Pub × Sec) : FiniteRealLaw Pub :=
  (uniform Tape).map (fun tape => (keyGen tape).1)

set_option backward.isDefEq.respectTransparency false in
/-- The exact counting formula for the actual KeyGen pushforward. A failure
output is counted by this same formula, with no renormalization. -/
theorem actualKeyLaw_weight {Tape Pub Sec : Type*}
    [Fintype Tape] [Nonempty Tape] [Fintype Pub] [DecidableEq Pub]
    (keyGen : Tape → Pub × Sec) (p : Pub) :
    (actualKeyLaw keyGen).weight p =
      ((Finset.univ.filter (fun tape => (keyGen tape).1 = p)).card : ℝ) /
        (Fintype.card Tape : ℝ) := by
  simp only [actualKeyLaw, map, uniform, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

/-- The real probability of any public event counts every random tape, including
those on which the total program returns an explicit failure. -/
theorem actualKeyLaw_prob {Tape Pub Sec : Type*}
    [Fintype Tape] [Nonempty Tape] [Fintype Pub]
    (keyGen : Tape → Pub × Sec) (G : Pub → Prop) :
    (actualKeyLaw keyGen).prob G =
      (uniform Tape).prob (fun tape => G (keyGen tape).1) := by
  exact prob_map _ _ _

/-- Every public test is exactly its expectation over all honest tapes. -/
theorem actualKeyLaw_expect {Tape Pub Sec : Type*}
    [Fintype Tape] [Nonempty Tape] [Fintype Pub]
    (keyGen : Tape → Pub × Sec) (test : Pub → ℝ) :
    (actualKeyLaw keyGen).expect test =
      (uniform Tape).expect (fun tape => test (keyGen tape).1) := by
  exact expect_map _ _ _

/-- The fresh classical-description context has mass D_KG(P) H(P)(d), allowing
arbitrary dependence of the classical description on the fresh public key. -/
noncomputable def freshContext (keyLaw : FiniteRealLaw A) (H : A → FiniteRealLaw B) :
    FiniteRealLaw (A × B) := keyLaw.joint H

/-- Composes key generation, a key-dependent description law, and a test's output
law. This identity exposes exactly which conditional output probability must be
proved; it never asserts unconditional IID samples across contexts. -/
theorem fresh_test_probability (keyLaw : FiniteRealLaw A) (H : A → FiniteRealLaw B)
    (Run : A × B → FiniteRealLaw C) (Accept : (A × B) × C → Prop) :
    ((freshContext keyLaw H).joint Run).prob Accept =
      keyLaw.expect (fun p => (H p).expect (fun d =>
        (Run (p, d)).prob (fun out => Accept ((p, d), out)))) := by
  rw [prob_joint]
  exact expect_joint _ _ _

/-- The composed public Boolean test, evaluated on the actual output law. -/
theorem fresh_boolean_test_probability (keyLaw : FiniteRealLaw A)
    (H : A → FiniteRealLaw B) (Run : A × B → FiniteRealLaw C)
    (test : (A × B) × C → Bool) :
    ((freshContext keyLaw H).joint Run).testAcceptance test =
      keyLaw.expect (fun p => (H p).expect (fun d =>
        (Run (p, d)).testAcceptance (fun out => test ((p, d), out)))) := by
  exact fresh_test_probability keyLaw H Run (fun outcome => test outcome = true)

/-- P3 specialized to the honest-law/fresh-description experiment. -/
theorem fresh_good_success (keyLaw : FiniteRealLaw A) (H : A → FiniteRealLaw B)
    (Run : A × B → FiniteRealLaw C) (Good : A × B → Prop)
    (Success : (A × B) × C → Prop) (ν : ℝ)
    (h_good : ∀ context, Good context →
      1 - ν ≤ (Run context).prob (fun out => Success (context, out))) :
    (freshContext keyLaw H).prob Good * (1 - ν) ≤
      ((freshContext keyLaw H).joint Run).prob Success :=
  good_event_probability_lower_bound _ _ _ _ _ h_good

end FiniteRealLaw
end NuSeal
