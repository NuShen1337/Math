module

public import Paper.CDFRounding
public import Paper.CDFNormalizer

@[expose] public section
namespace NuSeal.OriginalScalar.CDF
open Real

private abbrev rad (x : ℚ) := max 1 x.ceil.toNat
private abbrev count (R : ℕ) := max (3*R^2) (1089+clog (R+1)+6)
private abbrev prec (R : ℕ) := 1089+R^2+clog (64*count R)+8
private abbrev normBits (R : ℕ) := 1089+clog (R+1)+12
noncomputable abbrev eps : ℝ := 1/2^1089

private def finish (x S : ℚ) (R : ℕ) (v : ℤ × ℤ × ℤ × ℤ) :=
  let c := normalizer (normBits R)
  let rem := (R:ℚ)/2^(count R)
  let lo := max 0 (1/2+c.1*max 0 ((v.2.2.1:ℚ)/S-rem))
  let hi := min 1 (1/2+c.2*min x ((v.2.2.2:ℚ)/S+rem))
  let M := (2:ℚ)^1091
  (((M*lo).floor:ℚ)/M,((M*hi).ceil:ℚ)/M)

private theorem positive_eq (x : ℚ) : cdfPositive x 1089 =
    let R := rad x
    let S := (2:ℚ)^prec R
    finish x S R (state x S (count R)) := by
  let R := rad x
  let S := (2:ℚ)^prec R
  let start := ((S*x).floor,(S*x).ceil,(0:ℤ),(0:ℤ))
  let f (i : ℕ) (v : ℤ × ℤ × ℤ × ℤ) : Id (ForInStep (ℤ × ℤ × ℤ × ℤ)) :=
    let (l,h,a,b) := v
    let next (u v : ℤ) := pure (.yield (((l:ℚ)*ratio x i).floor, ((h:ℚ)*ratio x i).ceil,u,v))
    if i%2=0 then next (a+l) (b+h) else next (a-h) (b-l)
  have feq : f = fun i s => pure (.yield (advance x i s)) := by
    funext i s; rcases s with ⟨l,h,a,b⟩; by_cases p : i%2=0 <;> simp only [f,advance,p,ite_true,ite_false]
  change finish x S R (forIn (m := Id) [:count R] start f) = _
  rw [feq,for_iter]; rfl

private theorem unit_exp (R : ℕ) : exp ((R:ℝ)^2/2) ≤ (2:ℝ)^(R^2) := by
  have z : exp (1/2) < 2 := by
    have h : exp (1/2) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
    nlinarith only [h,exp_one_lt_three]
  rw [show (R:ℝ)^2/2 = (R^2:ℕ)*(1/2:ℝ) by push_cast; ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le z.le _

private theorem sizes (R : ℕ) (l : 1 ≤ R) (h : R ≤ 47) :
    1095 ≤ count R ∧ count R ≤ 6627 ∧ 1102 ≤ normBits R ∧ normBits R ≤ 1107 := by
  interval_cases R <;> decide

set_option exponentiation.threshold 2048 in
private theorem rounding_budget (R : ℕ) (l : 1 ≤ R) (h : R ≤ 47) :
    count R * exp ((R:ℝ)^2/2)/(2:ℝ)^prec R ≤ 26*eps ∧
    (R:ℝ)/(2:ℝ)^count R ≤ eps := by
  have c := sizes R l h
  have count_le : (count R:ℝ) ≤ 6627 := by exact_mod_cast c.2.1
  have M : (2:ℝ)^prec R = (2:ℝ)^1089 * 2^(R^2) * 2^(clog (64*count R))*256 := by
    dsimp only [prec]; rw [pow_add,pow_add,pow_add]; norm_num
  have logp : (1:ℝ) ≤ 2^(clog (64*count R)) := one_le_pow₀ (by norm_num)
  have p : (0:ℝ)<2^(R^2) := by positivity
  constructor
  · rw [M,div_le_iff₀ (by positivity)]
    apply (mul_le_mul count_le (unit_exp R) (exp_pos _).le (by norm_num)).trans
    dsimp only [eps]; ring_nf
    rw [Nat.mul_comm (count R) 64]; nlinarith only [mul_le_mul_of_nonneg_left logp p.le,p]
  · have hp : (2:ℝ)^1095 ≤ 2^count R := pow_le_pow_right₀ (by norm_num) c.1
    have hr : (R:ℝ) ≤ 47 := by exact_mod_cast h
    exact (div_le_div₀ (by norm_num) hr (by positivity) hp).trans (by norm_num [eps])

private theorem clip_low {a b z e : ℝ} (h : |a-z| ≤ e) (hz : b ≤ z) : |max b a-z| ≤ e := by
  have ⟨l,r⟩ := abs_le.mp h; apply abs_le.mpr
  rcases le_total b a with h | h <;> simp only [max_eq_right h,max_eq_left h] <;> constructor <;> linarith

private theorem clip_high {a b z e : ℝ} (h : |a-z| ≤ e) (hz : z ≤ b) : |min b a-z| ≤ e := by
  have ⟨l,r⟩ := abs_le.mp h; apply abs_le.mpr
  rcases le_total b a with h | h <;> simp only [min_eq_right h,min_eq_left h] <;> constructor <;> linarith

private theorem primitive_range (z : ℝ) (h : 0 ≤ z) : 0 ≤ primitive z ∧ primitive z ≤ z := by
  constructor
  · exact intervalIntegral.integral_nonneg h (fun x _ => (exp_pos _).le)
  · have le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun x : ℝ => exp (-x^2/2)) (g := fun _ => (1:ℝ)) h
      (by exact (by fun_prop : Continuous (fun x : ℝ => exp (-x^2/2))).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x _ => exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x]))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,primitive] using le

set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 1500000 in
theorem positive_mid (x : ℚ) (hx : 0 < x) (limit : x ≤ 47)
    (inRange : let y := 1/2+(√(2*π))⁻¹*primitive (x:ℝ); 0 ≤ y ∧ y ≤ 1) :
    |(((cdfPositive x 1089).1+(cdfPositive x 1089).2 : ℚ):ℝ)/2 -
      (1/2+(√(2*π))⁻¹*primitive (x:ℝ))| ≤ 32*eps := by
  let R := rad x
  let K := count R
  let S : ℚ := 2^prec R
  let st := state x S K
  let u : ℝ := primitive (x:ℝ)
  let c : ℝ := (√(2*π))⁻¹
  let y : ℝ := 1/2+c*u
  have rl : 1 ≤ R := le_max_left _ _
  have rh : R ≤ 47 := max_le (by decide) ((Int.toNat_le).mpr (Rat.ceil_le_iff.mpr (by exact_mod_cast limit)))
  have xr : (x:ℝ) ≤ R := by
    have a : x ≤ (x.ceil:ℚ) := Rat.le_ceil
    have b : x.ceil ≤ (R:ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast (le_max_right 1 x.ceil.toNat))
    exact (Rat.cast_le.mpr a).trans (by exact_mod_cast (Int.cast_le (R := ℝ)).mpr b)
  have xp : 0 ≤ (x:ℝ) := by exact_mod_cast hx.le
  have sp : (0:ℝ) < S := by dsimp [S]; positivity
  have ep : 0 ≤ eps := by positivity
  have sz := sizes R rl rh
  have bud := rounding_budget R rl rh
  have ru := state_accuracy x S R K xp xr
  have tail := taylor_error (x:ℝ) R K xp xr (le_max_left ..)
  have normal := normalizer_accuracy (normBits R) sz.2.2.1 sz.2.2.2
  let rem : ℝ := (R:ℝ)/2^K
  have raw (a : ℤ) (err : |(a:ℝ)-(S:ℝ)*signedSum x K| ≤ K*exp ((R:ℝ)^2/2)) :
      |(a:ℝ)/(S:ℝ)-u| ≤ 28*eps := by
    apply (abs_sub_le _ (signedSum x K) _).trans
    have h : |(a:ℝ)/(S:ℝ)-signedSum x K| ≤ 26*eps := by
      have eqn : (a:ℝ)/S - signedSum x K = ((a:ℝ)-S*signedSum x K)/S := by field_simp
      rw [eqn,abs_div,abs_of_pos sp]
      apply (div_le_div_of_nonneg_right err sp.le).trans
      simpa only [S,K,Rat.cast_pow,Rat.cast_ofNat] using bud.1
    rw [abs_sub_comm (signedSum x K) u]
    change |u - signedSum x K| ≤ 2*(R:ℝ)/2^K at tail
    have rr : (R:ℝ)/2^K ≤ eps := bud.2
    rw [mul_div_assoc] at tail; linarith only [h,tail,rr]
  have pr := primitive_range (x:ℝ) xp
  have left0 : |max 0 ((st.2.2.1:ℝ)/S-rem)-u| ≤ 29*eps := by
    apply clip_low _ pr.1; rw [show (st.2.2.1:ℝ)/S-rem-u=((st.2.2.1:ℝ)/S-u)-rem by ring]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (show 0 ≤ rem by positivity)]
    linarith only [raw _ ru.1,bud.2]
  have right0 : |min (x:ℝ) ((st.2.2.2:ℝ)/S+rem)-u| ≤ 29*eps := by
    apply clip_high _ pr.2; rw [show (st.2.2.2:ℝ)/S+rem-u=((st.2.2.2:ℝ)/S-u)+rem by ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (show 0 ≤ rem by positivity)]
    linarith only [raw _ ru.2,bud.2]
  have uabs : |u| ≤ 47 := (abs_of_nonneg pr.1).le.trans (pr.2.trans (by exact_mod_cast limit))
  have cpos : 0 ≤ c := inv_nonneg.mpr (sqrt_nonneg _)
  have cup : c ≤ 1/2 := by
    rw [one_div]; dsimp only [c]; apply inv_anti₀ (by norm_num : (0:ℝ)<2)
    exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [two_le_pi])
  have weighted (v a : ℝ) (near : |v-c| ≤ 3/(2:ℝ)^1098) (err : |a-u| ≤ 29*eps) :
      |1/2+v*a-y| ≤ 30*eps := by
    have nv : |v| ≤ 1 := by
      have ⟨lo,hi⟩ := abs_le.mp near; apply abs_le.mpr; constructor <;> linarith only [lo,hi,cpos,cup]
    rw [show 1/2+v*a-y = v*(a-u)+(v-c)*u by dsimp only [y]; ring]
    apply (abs_add_le _ _).trans; rw [abs_mul,abs_mul]
    have p := mul_le_mul nv err (abs_nonneg _) zero_le_one
    have q := mul_le_mul near uabs (abs_nonneg _) (by positivity)
    dsimp only [eps] at *; linarith only [p,q]
  let low : ℚ := max 0 (1/2+(normalizer (normBits R)).1 * max 0
    ((st.2.2.1:ℚ)/S-(R:ℚ)/2^K))
  let high : ℚ := min 1 (1/2+(normalizer (normBits R)).2 * min x
    ((st.2.2.2:ℚ)/S+(R:ℚ)/2^K))
  have hl : |(low:ℝ)-y| ≤ 30*eps := by
    dsimp only [low]; push_cast; apply clip_low _ inRange.1
    exact weighted _ _ normal.1 left0
  have hh : |(high:ℝ)-y| ≤ 30*eps := by
    dsimp only [high]; push_cast; apply clip_high _ inRange.2
    exact weighted _ _ normal.2 right0
  let M : ℚ := 2^1091
  have rounded (v : ℚ) (a : ℤ) (h : |(v:ℝ)-y| ≤ 30*eps) (ha : |(a:ℝ)-((M*v:ℚ):ℝ)| ≤ 1) :
      |((a:ℚ)/M:ℝ)-y| ≤ 31*eps := by
    apply (abs_sub_le _ (v:ℝ) _).trans
    have mp : (0:ℝ)<M := by dsimp only [M]; positivity
    have he : (a:ℝ)/M-v = ((a:ℝ)-(M*v:ℚ))/M := by push_cast; field_simp
    push_cast; rw [he,abs_div,abs_of_pos mp]
    apply (add_le_add (div_le_div_of_nonneg_right ha mp.le) h).trans
    norm_num [M,eps]
  have p := abs_le.mp (rounded _ _ hl (rounding_unit (M*low)).1)
  have q := abs_le.mp (rounded _ _ hh (rounding_unit (M*high)).2)
  rw [positive_eq]
  change |(((((M*low).floor:ℚ)/M+((M*high).ceil:ℚ)/M):ℚ):ℝ)/2-y| ≤ _
  push_cast at p q ⊢
  apply abs_le.mpr; constructor <;> linarith only [p.1,p.2,q.1,q.2,ep]

end NuSeal.OriginalScalar.CDF
