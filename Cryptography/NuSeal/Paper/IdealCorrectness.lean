module

public import Paper.OriginalSecurity
public import Paper.RoundedNormal
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA FiniteLaw MeasureTheory ProbabilityTheory Real

private def kick (v : Fin q) (z : Fin q) : ℤ :=
  (if z < v then (q:ℤ) else 0) - v.val

/-- Exact centering at each prequantization value, including residue zero. -/
private theorem kick_zero (v : Fin q) : (mean fun z : Fin q => (kick v z : ℝ)) = 0 := by
  have count : (Finset.univ.filter (fun z : Fin q => z < v)).card = v.val := by
    rw [show Finset.univ.filter (fun z : Fin q => z < v) = Finset.Iio v from by ext; simp, Fin.card_Iio]
  simp only [mean, kick, Int.cast_sub, apply_ite, Int.cast_natCast, Int.cast_zero,
    Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, count,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem kick_mgf (v : Fin q) (t : ℝ) :
    (mean fun z : Fin q => exp (t*kick v z)) ≤ exp (t^2*(q:ℝ)^2/8) := by
  let μ := (PMF.uniformOfFintype (Fin q)).toMeasure
  have uniform_integral (f : Fin q → ℝ) : (∫ z, f z ∂μ) = mean f := by
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, mean, div_eq_mul_inv, mul_comm (Fintype.card (Fin q):ℝ)⁻¹, Finset.sum_mul]
  let X (z : Fin q) : ℝ := kick v z
  have bounds : ∀ᵐ z ∂μ, X z ∈ Set.Icc (-(v.val:ℝ)) ((q:ℝ)-v.val) := by
    apply Filter.Eventually.of_forall; intro z; dsimp [X,kick]; split <;> constructor <;> push_cast <;> linarith
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
    (X := X) (Measurable.of_discrete.aemeasurable) bounds ((uniform_integral X).trans (kick_zero v))
  have g := h.mgf_le t
  rw [mgf, uniform_integral] at g
  convert g using 1
  congr 1
  simp only [sub_neg_eq_add, sub_add_cancel, NNReal.coe_pow, NNReal.coe_div,
    coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), NNReal.coe_ofNat]
  ring

private def cut (a : Nat) (z : ZMod q) : Fin q :=
  ⟨grid*((a : ZMod q)+z).val % q, Nat.mod_lt _ (NeZero.pos q)⟩

private def idealSlot (a : Nat) (e : ZMod q) (z : Fin q) : ℤ :=
  grid*e.valMinAbs + kick (cut a e) z

private theorem slot_mgf (a : Nat) (t : ℝ) :
    (roundedLaw.avg fun e => mean fun z : Fin q => exp (t*idealSlot a e z)) ≤
      exp (|t| * grid/2 + t^2*((grid:ℝ)^2*(sigma:ℝ)^2 + (q:ℝ)^2/4)/2) := by
  let u := t*(grid:ℝ)
  have one (e : ZMod q) :
      (mean fun z : Fin q => exp (t*idealSlot a e z)) ≤
      exp (u*e.valMinAbs)*exp (t^2*(q:ℝ)^2/8) := by
    have eqn (z : Fin q) : t*idealSlot a e z = u*e.valMinAbs + t*kick (cut a e) z := by
      simp only [idealSlot, Int.cast_add, Int.cast_mul, Int.cast_natCast, u]; ring
    simp_rw [eqn,exp_add]
    rw [show (mean fun z : Fin q => exp (u*e.valMinAbs)*exp (t*kick (cut a e) z)) =
       exp (u*e.valMinAbs)*(mean fun z : Fin q => exp (t*kick (cut a e) z)) by
      simp only [mean, ← Finset.mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left (kick_mgf _ _) (exp_pos _).le
  unfold avg
  calc
    _ ≤ ∑ e, roundedLaw.mass e * (exp (u*e.valMinAbs)*exp (t^2*(q:ℝ)^2/8)) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (one e) (roundedLaw.nonneg e)
    _ = (∑ e : ZMod q, gaussianMass e * exp (u*e.valMinAbs)) * exp (t^2*(q:ℝ)^2/8) := by
      simp only [← mul_assoc, ← Finset.sum_mul, roundedLaw]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (rounded_mgf u) (exp_pos _).le).trans_eq
      rw [← exp_add]; dsimp only [u]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) grid)]
      congr 1; ring

private theorem coeff_bounds (pk : PublicKey) (x : Secret) (ok : LegalKey pk x) (j : Fin bits) :
    (∑ i : Row, |(coefficient (x j) j i : ℝ)|) ≤ 320001 ∧
    (∑ i : Row, (coefficient (x j) j i : ℝ)^2) ≤ 1+1600^2 := by
  have left (i : Fin m) : coefficient (x j) j (Fin.castAdd bits i) = -x j i := by
    simp [coefficient, i.isLt]
  have right (k : Fin bits) : coefficient (x j) j (Fin.natAdd m k) = if j = k then 1 else 0 := by
    simp [coefficient, Fin.ext_iff, eq_comm]
  have sq := ok.1 j
  change ∑ i, x j i ^ 2 ≤ 1600^2 at sq
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℤ) Finset.univ
    (fun _ : Fin m => (1:ℤ)) (fun i => |x j i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs, m, Nat.cast_ofNat] at cs
  have lin : ∑ i, |x j i| ≤ 320000 := by nlinarith only [sq, cs]
  constructor
  · exact_mod_cast (show (∑ i : Row, |coefficient (x j) j i|) ≤ 320001 by
      rw [Fin.sum_univ_add]; simp only [left,right,abs_neg,apply_ite,abs_one,abs_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]; omega)
  · exact_mod_cast (show (∑ i : Row, coefficient (x j) j i ^ 2) ≤ 1+1600^2 by
      rw [Fin.sum_univ_add]; simp only [left,right,neg_sq,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]; omega)

private noncomputable abbrev width : ℝ := (grid:ℝ)^2*(sigma:ℝ)^2 + (q:ℝ)^2/4
private noncomputable abbrev budget (θ : ℝ) :=
  |θ| * grid/2*320001 + θ^2*width/2*(1+1600^2)

private def totalSlot (a : Row → Nat) (c : Row → ℤ) (e : Response) (z : GridResidues) : ℤ :=
  ∑ i, c i * idealSlot (a i) (e i) (z i)

private theorem iid_product {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (p : FiniteLaw J)
    (f : I → J → ℝ) : (p.iid I).avg (fun v => ∏ i, f i (v i)) = ∏ i, p.avg (f i) := by
  simp only [avg, iid, ← Finset.prod_mul_distrib, Fintype.prod_sum]

private theorem row_moment (a : Row → Nat) (x : Secret) (pk : PublicKey) (ok : LegalKey pk x)
    (j : Fin bits) (θ : ℝ) :
    (normalLaw.avg fun e => uniform.avg fun z : GridResidues =>
      exp (θ*totalSlot a (coefficient (x j) j) e z)) ≤ exp (budget θ) := by
  let c := coefficient (x j) j
  let f (i : Row) (e : ZMod q) (z : Fin q) := exp ((θ*c i) * idealSlot (a i) e z)
  have eqn (e z) : exp (θ*totalSlot a c e z) = ∏ i : Row, f i (e i) (z i) := by
    simp only [totalSlot, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← mul_assoc, exp_sum, f]
  have gauss : normalLaw = roundedLaw.iid Row := by ext; rfl
  change (normalLaw.avg fun e => uniform.avg fun z : GridResidues => exp (θ*totalSlot a c e z)) ≤ _
  simp_rw [eqn]; rw [gauss, ← iid_uniform (I := Row) (J := Fin q)]
  simp_rw [iid_product]
  rw [iid_product roundedLaw (fun i e => (uniform : FiniteLaw (Fin q)).avg (f i e))]
  calc
    _ ≤ ∏ i : Row, exp (|θ*c i| * grid/2 + (θ*c i)^2*width/2) := by
      apply Finset.prod_le_prod₀
      · intro i _; exact Finset.sum_nonneg fun e _ => mul_nonneg (roundedLaw.nonneg e)
          (Finset.sum_nonneg fun z _ => mul_nonneg (uniform.nonneg z) (exp_pos _).le)
      · intro i _; simp only [avg_uniform]; exact slot_mgf _ _
    _ ≤ _ := by
      rw [← exp_sum]; apply exp_le_exp.mpr
      have eqs : (∑ i : Row, (|θ*c i| * grid/2 + (θ*c i)^2*width/2)) =
          |θ| * grid/2*(∑ i, |(c i:ℝ)|) + θ^2*width/2*(∑ i, (c i:ℝ)^2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; rw [abs_mul]; ring
      rw [eqs]; obtain ⟨lin,sq⟩ := coeff_bounds pk x ok j
      have h₁ : 0 ≤ |θ| * (grid:ℝ)/2 := div_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
      have h₂ : 0 ≤ θ^2*width/2 := div_nonneg (mul_nonneg (sq_nonneg _) (by norm_num [width,grid,q,sigma])) (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left lin h₁) (mul_le_mul_of_nonneg_left sq h₂)

private abbrev gridWord (z : GridResidues) (i : Row) := BitVec.ofNat 1094 (z i).val

set_option exponentiation.threshold 2048 in
private theorem slot_spec (pk : PublicKey) (x : Secret) (s : Word bits) (r : Mask)
    (e : Response) (z : GridResidues) (j : Fin bits) :
    gridResidual pk x s r (fun i => (e i).valMinAbs) (gridWord z) j =
      totalSlot (fun i => linear pk r i + shift s i) (coefficient (x j) j) e z := by
  unfold gridResidual; rw [project_sum]
  apply Finset.sum_congr rfl; intro i _
  have index : (response pk r (fun k => (e k).valMinAbs) + offset s) i =
      ((linear pk r i + shift s i : Nat) : ZMod q) + e i := by
    simp only [response,Pi.add_apply,Int.cast_add,Int.cast_natCast,ZMod.coe_valMinAbs,offset,Nat.cast_add]
    abel
  have fit : (z i).val < 2^1094 := (z i).isLt.trans_le (by norm_num [q])
  simp only [index,quantError,gridWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt (z i).isLt,idealSlot,kick,cut,Fin.lt_def]

private theorem fixed_grid_tail (pk : PublicKey) (x : Secret) (ok : LegalKey pk x)
    (s : Word bits) (r : Mask) (θ : ℝ) (ht : 0 < θ) :
    (normalLaw.avg fun e => uniform.avg (failureTest pk x s r e)) ≤
      bits * ((exp (budget θ) + exp (budget (-θ)))/exp (θ*center/2)) := by
  let a i := linear pk r i + shift s i
  let v (j : Fin bits) := totalSlot a (coefficient (x j) j)
  let M (j : Fin bits) (u : ℝ) (e : Response) (z : GridResidues) := exp (u*v j e z)
  let d := exp (θ*center/2)
  let b (j : Fin bits) (e : Response) (z : GridResidues) := (M j θ e z + M j (-θ) e z)/d
  have one (e z) : failureTest pk x s r e z ≤ ∑ j, b j e z := by
    have pos (j) : 0 ≤ b j e z := div_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le) (exp_pos _).le
    by_cases h : ∀ j, 2*|v j e z| < center
    · have good := decode_grid_of_small pk x ok s r (fun i => (e i).valMinAbs) (gridWord z)
          (fun j => (slot_spec pk x s r e z j).symm ▸ h j)
      simp only [response_cast,ZMod.coe_valMinAbs] at good
      change indicator (decide (decode x (gridCipher (_ + offset s) (gridWord z)) ≠ some s)) ≤ _
      rw [good]; simpa only [ne_self_iff_false, decide_false,indicator,Bool.false_eq_true,ite_false]
        using Finset.sum_nonneg (s := Finset.univ) (fun j _ => pos j)
    · push Not at h; obtain ⟨j,hj⟩ := h
      have boundary := two_sided_indicator θ ht (v j e z)
      simp only [hj, decide_true, indicator, ite_true] at boundary
      exact (ind_range _).2.trans (boundary.trans (Finset.single_le_sum (fun k _ => pos k) (Finset.mem_univ j)))
  have rows (j : Fin bits) (u : ℝ) :
      (normalLaw.avg fun e => uniform.avg (M j u e)) ≤ exp (budget u) := row_moment a x pk ok j u
  have row (j) : (normalLaw.avg fun e => uniform.avg (b j e)) ≤
      (exp (budget θ)+exp (budget (-θ)))/d := by
    change (normalLaw.avg fun e => uniform.avg fun z => (M j θ e z + M j (-θ) e z)/d) ≤ _
    simp_rw [avg_pair_div]
    exact div_le_div_of_nonneg_right (add_le_add (rows j θ) (rows j (-θ))) (exp_pos _).le
  apply (avg_mono _ (fun e => avg_mono _ (one e))).trans
  simp_rw [avg_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => row j)

set_option exponentiation.threshold 2048 in
theorem ideal_failure_274 (pk : PublicKey) (x : Secret) (ok : LegalKey pk x) (s : Word bits) :
    idealFailure pk x s < 1/(2:ℝ)^274 := by
  have pos : 0 < paperTilt := by norm_num [paperTilt,grid,q,sigma]
  have algebra : budget paperTilt - paperTilt*center/2 < -(283*(347/500 : ℝ)) := by
    norm_num [budget,abs_of_pos pos,paperTilt,width,center,grid,q,sigma]
  have logbound : budget paperTilt - paperTilt*center/2 < -((283:Nat)*log 2) := by
    push_cast; linarith only [algebra,log_two_lt_d9]
  have tail := exp_lt_exp.mpr logbound
  rw [exp_sub,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at tail
  unfold idealFailure
  apply lt_of_le_of_lt (avg_mono maskLaw (fun r => fixed_grid_tail pk x ok s r paperTilt pos))
  rw [avg_const]
  have same : budget (-paperTilt) = budget paperTilt := by simp only [budget,abs_neg,neg_sq]
  rw [same, add_div]; norm_num only [bits,Nat.cast_ofNat] at *
  linarith only [tail]

set_option exponentiation.threshold 2048 in
theorem native_failure_bound (pk : PublicKey) (x : Secret) (ok : LegalKey pk x) (s : Word bits) :
    batchFailure pk x s <
      1/(2:ℝ)^274 + (m+bits : Nat)*wordErrorLaw.tv roundedLaw + 1/(2:ℝ)^1044 := by
  have e := (abs_le.mp (failure_coupling pk x s)).2
  linarith only [e, ideal_failure_274 pk x ok s]

end NuSeal.OriginalScalar
