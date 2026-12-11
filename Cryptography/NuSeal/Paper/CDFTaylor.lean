module

public import Paper.CDFIntegral
public import Paper.CDFArithmetic

@[expose] public section
namespace NuSeal.OriginalScalar.CDF
open Real Finset MeasureTheory

noncomputable def term (z : ℝ) (i : ℕ) := z^(2*i+1)/(2^i*(i.factorial:ℝ)*(2*i+1))

private theorem term_integral (z : ℝ) (i : ℕ) :
    (∫ t in (0:ℝ)..z, (-t^2/2)^i/(i.factorial:ℝ)) = (-1:ℝ)^i * term z i := by
  have eqn (t : ℝ) : (-t^2/2)^i/(i.factorial:ℝ) =
      ((-1:ℝ)^i/(2^i*(i.factorial:ℝ)))*t^(2*i) := by
    rw [div_pow,neg_eq_neg_one_mul (t^2),mul_pow,← pow_mul]; ring
  simp_rw [eqn]; rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [Nat.cast_mul,Nat.cast_ofNat,zero_pow (by omega : 2*i+1 ≠ 0),sub_zero,term]
  simp only [div_eq_mul_inv,mul_inv]; ring

private theorem factorial_lower (R K : ℕ) (hk : 3*R^2 ≤ K) :
    ((R:ℝ)^2)^K ≤ (K.factorial:ℝ) := by
  have h := pow_div_factorial_le_exp (x := (K:ℝ)) (Nat.cast_nonneg _) K
  have he : exp (K:ℝ) ≤ (3:ℝ)^K := by
    rw [← mul_one (K:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  have a := (div_le_iff₀ (by positivity : 0 < (K.factorial:ℝ))).mp (h.trans he)
  have cast : (3:ℝ)*(R:ℝ)^2 ≤ K := by exact_mod_cast hk
  have t := (pow_le_pow_left₀ (by positivity) cast K).trans a
  rw [mul_pow] at t
  exact le_of_mul_le_mul_left t (by positivity : 0 < (3:ℝ)^K)

theorem taylor_error (z : ℝ) (R K : ℕ) (hz : 0 ≤ z) (zr : z ≤ R) (hk : 3*R^2 ≤ K) :
    |primitive z - ∑ i ∈ range K, (-1:ℝ)^i * term z i| ≤ 2*R/(2:ℝ)^K := by
  let poly (t : ℝ) := ∑ i ∈ range K, (-t^2/2)^i/(i.factorial:ℝ)
  have pieces (i : ℕ) : Continuous (fun t : ℝ => (-t^2/2)^i/(i.factorial:ℝ)) := by fun_prop
  have integr : (∫ t in (0:ℝ)..z, poly t) = ∑ i ∈ range K, (-1:ℝ)^i * term z i := by
    unfold poly
    rw [intervalIntegral.integral_finsetSum (fun i _ => (pieces i).intervalIntegrable _ _)]
    simp only [term_integral]
  have bound (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ z) : |exp (-t^2/2) - poly t| ≤ 2/(2:ℝ)^K := by
    let y : ℝ := -t^2/2
    have ya : |y| = t^2/2 := by dsimp [y]; rw [abs_of_nonpos (by nlinarith only [sq_nonneg t] : -t^2/2 ≤ 0)]; ring
    have ts := pow_le_pow_left₀ lo (hi.trans zr) 2
    have hK : (3:ℝ)*(R:ℝ)^2 ≤ K := by exact_mod_cast hk
    have ratio : ‖(y:ℂ)‖/(K+1:ℕ) ≤ (1/2:ℝ) := by
      rw [Complex.norm_real,Real.norm_eq_abs,ya,div_le_iff₀ (by positivity)]; push_cast; linarith only [ts,hK,sq_nonneg (R:ℝ)]
    have taylor := Complex.exp_bound' (x := (y:ℂ)) (n := K) ratio
    have real_bound : |exp y-poly t| ≤ |y|^K/(K.factorial:ℝ)*2 := by
      unfold poly; change |exp y-∑ i ∈ range K, y^i/(i.factorial:ℝ)| ≤ _
      rw [← Real.norm_eq_abs,← Complex.norm_real (exp y - _)]
      simpa only [Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_sum,Complex.ofReal_div,
        Complex.ofReal_pow,Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs] using taylor
    apply real_bound.trans
    rw [ya,div_pow]
    have p := (pow_le_pow_left₀ (sq_nonneg t) ts K).trans (factorial_lower R K hk)
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2^K)).mpr
    field_simp; linarith only [p]
  rw [← integr,primitive,← intervalIntegral.integral_sub ((by fun_prop : Continuous (fun t : ℝ => exp (-t^2/2))).intervalIntegrable 0 z)
    (by unfold poly; exact (continuous_finsetSum _ (fun i _ => pieces i)).intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := z)
    (C := 2/(2:ℝ)^K) (f := fun t : ℝ => exp (-t^2/2)-poly t) (by
      intro t ht; rw [Set.uIoc_of_le hz] at ht
      exact (Real.norm_eq_abs _).symm ▸ bound t ht.1.le ht.2)
  apply h.trans; rw [sub_zero,abs_of_nonneg hz]; apply le_trans (mul_le_mul_of_nonneg_left zr (by positivity)); ring_nf; rfl

end NuSeal.OriginalScalar.CDF
