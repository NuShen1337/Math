module

public import Paper.SecretSampler
public import Paper.ScalarHybrid
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA FiniteLaw Real

abbrev MainTape := Fin m → Word 1069
def mainColumn (a : MainTape) := fun i => secretValue (a i)
noncomputable abbrev clipProbability := mean fun a : MainTape =>
  if (1600:ℤ)^2 < coeffNormSq (mainColumn a) then (1:ℝ) else 0

private def outlier (w : Word 1069) : ℕ := if 3 < (secretValue w).natAbs then 1 else 0

private theorem many_outliers (a : MainTape) (h : 1600^2 < coeffNormSq (mainColumn a)) :
    1001 ≤ ∑ i, outlier (a i) := by
  have sq (w : Word 1069) : secretValue w ^ 2 ≤ 9 + 2200*(outlier w:ℤ) := by
    have short := secret_support w
    dsimp only [outlier]; split
    · simp only [Nat.cast_one,mul_one]; rw [← sq_abs,Int.abs_eq_natAbs]; exact_mod_cast (Nat.pow_le_pow_left short 2)
    · rename_i small; simp only [Nat.cast_zero,mul_zero,add_zero]
      have bound : (secretValue w).natAbs ≤ 3 := by omega
      rw [← sq_abs,Int.abs_eq_natAbs]; exact_mod_cast (Nat.pow_le_pow_left bound 2)
  have S := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sq (a i))
  change (1600:ℤ)^2 < ∑ i,secretValue (a i)^2 at h
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum] at S
  norm_num only [m,Nat.cast_ofNat,Int.reduceMul,Int.reducePow] at S h
  omega

private theorem product_mean {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (f : V → ℝ) : (mean fun a : I → V => ∏ i, f (a i)) = (mean f)^(Fintype.card I) := by
  rw [← avg_uniform,← iid_uniform (I := I) (J := V),← avg_uniform (f := f)]
  simp only [avg,iid,← Finset.prod_mul_distrib,← Fintype.prod_sum (fun (_ : I) (v : V) =>
    (uniform : FiniteLaw V).mass v * f v),Finset.prod_const,Finset.card_univ]

set_option exponentiation.threshold 4096 in
theorem clipping_bias : clipProbability < 1/(4*(2:ℝ)^1044) := by
  let g (w : Word 1069) : ℝ := 4^outlier w
  have form (w) : g w = 1+3*(if 3<(secretValue w).natAbs then (1:ℝ) else 0) := by
    dsimp [g,outlier]; split <;> norm_num
  have e : mean g ≤ 1+3/1024 := by
    rw [show g = _ from funext form]; rw [mean_add,mean_const,← avg_uniform,avg_scalar,avg_uniform]
    linarith only [secret_tail]
  have gp : 0 ≤ mean g := (mean_const (A := Word 1069) 0).symm.le.trans
    (mean_mono fun w => by dsimp [g]; positivity)
  have indicator (a : MainTape) : (if 1600^2 < coeffNormSq (mainColumn a) then (1:ℝ) else 0) ≤
      (∏ i,g (a i))/4^1001 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<4^1001)).mpr
    split
    · rename_i h
      simp only [one_mul,g,Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ (by norm_num) (many_outliers a h)
    · rw [zero_mul]; exact Finset.prod_nonneg (fun i _ => by dsimp [g]; positivity)
  apply lt_of_le_of_lt (mean_mono indicator); rw [mean_div,product_mean,Fintype.card_fin]
  have bound : (mean g)^m ≤ exp (118:ℝ) := by
    apply (pow_le_pow_left₀ gp (e.trans (by linarith only [add_one_le_exp (3/1024:ℝ)] : 1+3/1024 ≤ exp (3/1024))) m).trans
    rw [← exp_nat_mul]; apply exp_le_exp.mpr; norm_num [m]
  have small : exp (118:ℝ) ≤ (4:ℝ)^118 := by
    rw [show (118:ℝ)=(118:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_three]) _
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (bound.trans small) (by positivity))
  norm_num

end NuSeal.OriginalScalar
