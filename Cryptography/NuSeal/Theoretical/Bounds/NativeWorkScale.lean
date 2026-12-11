import Theoretical.Bounds.NativeWorkBudget

noncomputable section
namespace NuSeal.NativeWork
open Filter WrapperResources

def scale (δ : ℝ) (n : ℕ) := n + 2 ^ ⌈(n : ℝ)^δ⌉₊

theorem le_scale (δ : ℝ) (n : ℕ) : n ≤ scale δ n := Nat.le_add_right _ _

theorem scale_injective {δ : ℝ} (hδ : 0 ≤ δ) : Function.Injective (scale δ) := by
  apply StrictMono.injective
  intro a b hab
  have hc := Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg a)
    (Nat.cast_le.mpr hab.le : (a:ℝ) ≤ b) hδ)
  exact Nat.add_lt_add_of_lt_of_le hab (Nat.pow_le_pow_right (by decide) hc)

def indexAt (W : ℕ → ℕ) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, W n = m then Classical.choose h else 0

private theorem indexAt_exact {W : ℕ → ℕ} (hi : Function.Injective W) (n : ℕ) :
    indexAt W (W n) = n := by
  have h : ∃ j, W j = W n := ⟨n,rfl⟩
  unfold indexAt
  rw [dite_eq_left h]
  exact hi (Classical.choose_spec h)

theorem within_iff_reindexed {W f : ℕ → ℕ} (hi : Function.Injective W) :
    Within W f ↔ PolynomiallyBounded (fun m => f (indexAt W m)) := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p.add (Monomial.const (f 0)), fun m => ?_⟩
    have h := p.eval_add (Monomial.const (f 0)) m
    rw [Monomial.eval_const] at h
    change f (indexAt W m) ≤ _
    unfold indexAt
    split
    · rename_i hit
      have hb := hp (Classical.choose hit)
      rw [Classical.choose_spec hit] at hb
      omega
    · omega
  · rintro ⟨p,hp⟩
    exact ⟨p,fun n => by simpa only [indexAt_exact hi] using hp (W n)⟩

private theorem exponent_dominates_index {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, n ≤ 2^⌈(n:ℝ)^δ⌉₊ := by
  have h := (isLittleO_log_rpow_atTop hδ).bound (Real.log_pos (by norm_num : (1:ℝ)<2))
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [eventually_ge_atTop (1:ℕ), hn] with n hn h
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0:ℝ) < n := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (Real.rpow_nonneg hx.le δ)] at h
  have h' : (n:ℝ) ≤ (2:ℝ)^((n:ℝ)^δ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    convert Real.exp_le_exp.mpr h using 1
    rw [Real.exp_log hx]
  exact_mod_cast h'.trans (show (2:ℝ)^((n:ℝ)^δ) ≤ (2:ℝ)^⌈(n:ℝ)^δ⌉₊ by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))

/-- A polynomial in the charged budget has log-size at most a constant
times the same stretched exponent. No primitive security is used here. -/
theorem log_size (p : Monomial) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, (p.eval (scale δ n) : ℝ) ≤ (2:ℝ)^((K:ℝ)*(n:ℝ)^δ) := by
  refine ⟨p.coefficient+4*p.degree, ?_⟩
  filter_upwards [exponent_dominates_index hδ, eventually_ge_atTop (1:ℕ)] with n hn h1
  let k := ⌈(n:ℝ)^δ⌉₊
  have hk : (k:ℝ) ≤ (n:ℝ)^δ + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^δ)).le
  have hu : (1:ℝ) ≤ (n:ℝ)^δ := Real.one_le_rpow (by exact_mod_cast h1) hδ.le
  have hscale : scale δ n+1 ≤ 2^(k+2) := by
    change n ≤ 2^k at hn
    change n+2^k+1 ≤ _
    rw [pow_add]
    have : 0 < 2^k := by positivity
    omega
  have hnum : p.eval (scale δ n) ≤ 2^(p.coefficient + (k+2)*p.degree) := by
    rw [Monomial.eval, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hscale _)
  have he : ((p.coefficient + (k+2)*p.degree : ℕ):ℝ) ≤
      ((p.coefficient+4*p.degree : ℕ):ℝ)*(n:ℝ)^δ := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg p.degree),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p.degree),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p.coefficient)]
  calc
    _ ≤ (2:ℝ)^(p.coefficient + (k+2)*p.degree) := by exact_mod_cast hnum
    _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

theorem local_fit (p : Monomial) {δ σ : ℝ} (hδ : 0 < δ) (h : δ < σ) :
    ∀ᶠ n : ℕ in atTop, p.eval (scale δ n) ≤ cap σ n := by
  obtain ⟨K,hK⟩ := log_size p hδ
  have hx := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (NativeComplexity.exponent_slack 1 (δ := δ) (σ := σ) (by simpa using h) K)
  filter_upwards [hK,hx] with n hn hx
  apply Nat.le_floor
  exact hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using hx))

theorem cap_mono {σ : ℝ} (hσ : 0 ≤ σ) {n m : ℕ} (hn : n ≤ m) : cap σ n ≤ cap σ m :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn) hσ))

theorem below_band {C d lam M : ℕ} (hC : 0 < C) (hd : 1 ≤ d)
    (hm : M ∈ NativeComplexity.band C d lam) : lam ≤ M := by
  have h := ((mem_actualRoleSourceMenu_iff ..).mp (NativeComplexity.band_subset _ _ _ hm)).2.1
  unfold reductionIndexBound at h
  exact (Nat.le_succ _).trans ((Nat.le_self_pow (by omega : d ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ hC).trans h))

theorem band_fit (p : Monomial) {C d : ℕ} (hC : 0 < C) (hd : 1 ≤ d) {δ σ : ℝ}
    (hδ : 0 < δ) (h : (d:ℝ)*δ < σ) :
    ∀ᶠ lam : ℕ in atTop, ∀ M ∈ NativeComplexity.band C d lam, p.eval (scale δ M) ≤ cap σ lam := by
  obtain ⟨K,hK⟩ := log_size p hδ
  obtain ⟨a,ha⟩ := eventually_atTop.mp hK
  filter_upwards [eventually_ge_atTop a,
    NativeComplexity.band_log_budget C d (K := (K:ℝ)) hδ.le (Nat.cast_nonneg _) h] with lam hl hb
  intro M hm
  apply Nat.le_floor
  exact (ha M (hl.trans (below_band hC hd hm))).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hb M hm))

end NuSeal.NativeWork
