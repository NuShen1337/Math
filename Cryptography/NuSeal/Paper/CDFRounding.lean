module

public import Paper.CDFTaylor

@[expose] public section
namespace NuSeal.OriginalScalar.CDF
open Real Finset

def ratio (x : ℚ) (i : ℕ) := x*x*(2*i+1:ℕ)/(2*(i+1)*(2*i+3):ℕ)

def advance (x : ℚ) (i : ℕ) (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (l,h,a,b) := v
  (((l:ℚ)*ratio x i).floor, ((h:ℚ)*ratio x i).ceil,
    if i%2=0 then a+l else a-h, if i%2=0 then b+h else b-l)

def state (x S : ℚ) (i : ℕ) := iter (advance x) ((S*x).floor,(S*x).ceil,0,0) i

theorem rounding_unit (x : ℚ) :
    |(x.floor:ℝ)-(x:ℝ)| ≤ 1 ∧ |(x.ceil:ℝ)-(x:ℝ)| ≤ 1 := by
  have fl : x.floor = ⌊(x:ℝ)⌋ := (Rat.floor_cast x).symm
  have ce : x.ceil = ⌈(x:ℝ)⌉ := by rw [Rat.ceil_cast,Rat.ceil_eq_neg_floor_neg]; change -⌊-x⌋ = ⌈x⌉; rw [Int.floor_neg,neg_neg]
  rw [fl,ce]; constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [Int.floor_le (x:ℝ),Int.lt_floor_add_one (x:ℝ),Int.le_ceil (x:ℝ),Int.ceil_lt_add_one (x:ℝ)]

private noncomputable def W (u : ℝ) (i : ℕ) := ∑ k ∈ range (i+1), u^k/(k.factorial:ℝ)

private theorem width_step (u : ℝ) (hu : 0 ≤ u) (i : ℕ) :
    1 + W u i*(u/(i+1)) ≤ W u (i+1) := by
  unfold W; rw [Finset.sum_range_succ' (fun k => u^k/(k.factorial:ℝ)) (i+1)]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Finset.sum_mul]
  rw [add_comm 1]; apply add_le_add_left
  apply Finset.sum_le_sum; intro k hk
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
  have le : (k:ℝ)+1 ≤ i+1 := by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  calc
    _ = (u^k*u/(k.factorial:ℝ))/(i+1) := by ring
    _ ≤ (u^k*u/(k.factorial:ℝ))/(k+1) := div_le_div_of_nonneg_left (by positivity) (by positivity) le
    _ = _ := by rw [div_div,mul_comm (k.factorial:ℝ)]

private theorem term_step (x : ℚ) (i : ℕ) : term (x:ℝ) (i+1) = term (x:ℝ) i * (ratio x i : ℝ) := by
  unfold term ratio; push_cast
  rw [show 2*(i+1)+1=(2*i+1)+2 by omega,pow_add _ (2*i+1) 2,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ (2:ℝ) i]
  field_simp; ring

private theorem ratio_est (x : ℚ) (R i : ℕ) (h₀ : 0 ≤ (x:ℝ)) (hR : (x:ℝ) ≤ R) :
    0 ≤ (ratio x i:ℝ) ∧ (ratio x i:ℝ) ≤ ((R:ℝ)^2/2)/(i+1) := by
  dsimp only [ratio]; push_cast; constructor
  · positivity
  · have h := pow_le_pow_left₀ h₀ hR 2
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 2*(i:ℝ)+1 by positivity),sq_nonneg (R:ℝ)]

noncomputable def signedSum (x : ℚ) (i : ℕ) := ∑ j ∈ range i, (-1:ℝ)^j * term (x:ℝ) j

/-- Outward rounding of every multiplication and the signed accumulation in the native loop. -/
theorem state_accuracy (x S : ℚ) (R N : ℕ) (hx : 0 ≤ (x:ℝ)) (hr : (x:ℝ) ≤ R) :
    let st := state x S N
    let total := (S:ℝ)*signedSum x N
    |(st.2.2.1:ℝ)-total| ≤ N*exp ((R:ℝ)^2/2) ∧
    |(st.2.2.2:ℝ)-total| ≤ N*exp ((R:ℝ)^2/2) := by
  let u := (R:ℝ)^2/2
  have un : 0 ≤ u := by positivity
  have all (i : ℕ) :
      let v := state x S i
      let t := (S:ℝ)*term (x:ℝ) i
      let b := (S:ℝ)*signedSum x i
      |(v.1:ℝ)-t| ≤ W u i ∧ |(v.2.1:ℝ)-t| ≤ W u i ∧
      |(v.2.2.1:ℝ)-b| ≤ i*exp u ∧ |(v.2.2.2:ℝ)-b| ≤ i*exp u := by
    induction i with
    | zero =>
      have co := rounding_unit (S*x)
      simpa [state,iter,term,signedSum,W] using co
    | succ i ih =>
      let st := state x S i
      let t := (S:ℝ)*term (x:ℝ) i
      let b := (S:ℝ)*signedSum x i
      change |(st.1:ℝ)-t| ≤ _ ∧ |(st.2.1:ℝ)-t| ≤ _ ∧ |(st.2.2.1:ℝ)-b| ≤ _ ∧ |(st.2.2.2:ℝ)-b| ≤ _ at ih
      obtain ⟨l,h,a,c⟩ := ih
      have r := ratio_est x R i hx hr
      have nn : 0 ≤ W u i := Finset.sum_nonneg (fun k _ => by positivity)
      have prop (v : ℤ) (z : ℤ) (hv : |(v:ℝ)-t| ≤ W u i)
          (hz : |(z:ℝ)-((v:ℝ)*(ratio x i:ℝ))| ≤ 1) :
          |(z:ℝ) - (S:ℝ)*term (x:ℝ) (i+1)| ≤ W u (i+1) := by
        rw [term_step,← mul_assoc]
        apply (abs_sub_le _ ((v:ℝ)*(ratio x i:ℝ)) _).trans
        rw [← sub_mul,abs_mul,abs_of_nonneg r.1]
        exact (add_le_add hz (mul_le_mul hv r.2 r.1 nn)).trans (width_step u un i)
      have ew : W u i ≤ exp u := sum_le_exp_of_nonneg un _
      have sum (z v : ℝ) (hz : |z-b| ≤ i*exp u) (hv : |v-t| ≤ W u i) :
          |(z+v)-(b+t)| ≤ (i+1)*exp u ∧ |(z-v)-(b-t)| ≤ (i+1)*exp u := by
        constructor
        · rw [show z+v-(b+t)=(z-b)+(v-t) by ring]
          linarith only [(abs_add_le _ _).trans (add_le_add hz (hv.trans ew))]
        · rw [show z-v-(b-t)=(z-b)-(v-t) by ring]
          linarith only [(abs_sub _ _).trans (add_le_add hz (hv.trans ew))]
      have low := prop st.1 _ l (by simpa only [Rat.cast_mul,Rat.cast_intCast] using (rounding_unit ((st.1:ℚ)*ratio x i)).1)
      have high := prop st.2.1 _ h (by simpa only [Rat.cast_mul,Rat.cast_intCast] using (rounding_unit ((st.2.1:ℚ)*ratio x i)).2)
      change _ ∧ _ ∧ _ ∧ _
      refine ⟨low,high,?_⟩
      have recur : signedSum x (i+1) = signedSum x i + (-1:ℝ)^i*term (x:ℝ) i := sum_range_succ .. 
      change |(((if i%2=0 then st.2.2.1+st.1 else st.2.2.1-st.2.1):ℤ):ℝ)-_| ≤ _ ∧
        |(((if i%2=0 then st.2.2.2+st.2.1 else st.2.2.2-st.1):ℤ):ℝ)-_| ≤ _
      by_cases en : i%2=0
      · have even : Even i := Nat.even_iff.mpr en
        simpa only [recur,ite_eq_left en,Int.cast_add,even.neg_pow,one_pow,one_mul,mul_add,Nat.cast_succ,t,b] using
          And.intro ((sum _ _ a l).1) ((sum _ _ c h).1)
      · have odd : Odd i := Nat.not_even_iff_odd.mp (by simpa only [Nat.even_iff] using en)
        simpa only [recur,ite_eq_right en,Int.cast_sub,odd.neg_pow,one_pow,neg_one_mul,mul_add,mul_neg,Nat.cast_succ,t,b,sub_eq_add_neg,
          Int.cast_add,Int.cast_neg] using And.intro ((sum _ _ a h).2) ((sum _ _ c l).2)
  exact (all N).2.2

end NuSeal.OriginalScalar.CDF
