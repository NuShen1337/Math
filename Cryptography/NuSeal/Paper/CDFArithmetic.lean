module

public import Statement.OriginalScalar
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

@[expose] public section
namespace NuSeal.OriginalScalar.CDF
open Real Finset
def iter {S : Type} (f : ℕ → S → S) (init : S) : ℕ → S
  | 0 => init
  | n+1 => f n (iter f init n)

theorem for_iter {S : Type} (f : ℕ → S → S) (init : S) (N : ℕ) :
    forIn (m := Id) [:N] init (fun i s => pure (.yield (f i s))) = iter f init N := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range']
  change (List.range N).foldl (fun b a => f a b) init = iter f init N
  induction N with
  | zero => rfl
  | succ N ih => simpa only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,iter] using congrArg (f N) ih

private def atanStep (a i : ℕ) (st : ℚ × ℚ) : ℚ × ℚ :=
  let d := st.1 / (2*i+1 : ℕ)
  (st.1 / (a*a:ℕ), if i%2 = 0 then st.2+d else st.2-d)

private theorem atan_eq (a N : ℕ) :
    let st := iter (atanStep a) (1/(a:ℚ),0) N
    let next := st.1/(2*N+1:ℕ)
    atanBounds a N = if N%2 = 0 then (st.2,st.2+next) else (st.2-next,st.2) := by
  unfold atanBounds
  change (let st := forIn (m := Id) [:N] (1/(a:ℚ),0) (fun i s => pure (.yield (atanStep a i s)))
          ; let next := st.1/(2*N+1:ℕ)
          ; if N%2=0 then (st.2,st.2+next) else (st.2-next,st.2)) = _
  rw [for_iter]

private noncomputable def atanTerm (x : ℝ) (i : ℕ) := x^(2*i+1)/(2*i+1:ℕ)
private theorem atan_state (a N : ℕ) :
    let st := iter (atanStep a) (1/(a:ℚ),0) N
    (st.1 : ℝ) = (a:ℝ)⁻¹^(2*N+1) ∧
    (st.2 : ℝ) = ∑ i ∈ range N, (-1:ℝ)^i * atanTerm (a:ℝ)⁻¹ i := by
  induction N with
  | zero => simp [iter]
  | succ n ih =>
    obtain ⟨pw,sm⟩ := ih
    simp only [iter,atanStep,Rat.cast_div]
    constructor
    · rw [pw,show 2*(n+1)+1=2*n+1+2 by omega,pow_add _ (2*n+1) 2,div_eq_mul_inv,Rat.cast_natCast,Nat.cast_mul,mul_inv,pow_two]
    · rw [sum_range_succ]
      by_cases en : n%2 = 0
      · have even : Even n := Nat.even_iff.mpr en
        simp only [en,ite_true,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,pw,sm,even.neg_pow,one_pow,one_mul,atanTerm]
      · have odd : Odd n := Nat.not_even_iff_odd.mp (by simpa only [Nat.even_iff] using en)
        simp only [en,ite_false,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,pw,sm,odd.neg_pow,one_pow,neg_one_mul,atanTerm]; ring

theorem atan_encloses (a N : ℕ) (ha : 1 < a) :
    ((atanBounds a N).1 : ℝ) ≤ arctan (a:ℝ)⁻¹ ∧ arctan (a:ℝ)⁻¹ ≤ (atanBounds a N).2 := by
  let x : ℝ := (a:ℝ)⁻¹
  have ax : 1 < (a:ℝ) := by exact_mod_cast ha
  have xp : 0 < x := inv_pos.mpr (by linarith)
  have xu : x < 1 := inv_lt_one_of_one_lt₀ ax
  have mono : Antitone (atanTerm x) := antitone_nat_of_succ_le (fun i => by
    unfold atanTerm
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one xp.le xu.le (by omega)) (by positivity)
    exact_mod_cast (show 2*i+1 ≤ 2*(i+1)+1 by omega))
  have h := Real.hasSum_arctan (x := x) (by simpa only [Real.norm_eq_abs,abs_of_pos xp] using xu)
  have lim : Filter.Tendsto (fun N => ∑ i ∈ range N, (-1:ℝ)^i*atanTerm x i) Filter.atTop (nhds (arctan x)) := by
    simpa only [atanTerm,mul_div_assoc] using h.tendsto_sum_nat
  have ⟨pw,sm⟩ := atan_state a N
  rw [atan_eq]
  by_cases en : N%2=0
  · obtain ⟨k,hk⟩ : ∃ k, N=2*k := ⟨N/2,by omega⟩
    have l := mono.alternating_series_le_tendsto lim k
    have u := mono.tendsto_le_alternating_series lim k
    rw [← hk] at l u; rw [sum_range_succ] at u
    have even : Even N := Nat.even_iff.mpr en
    simpa only [en,ite_true,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,pw,sm,x,atanTerm,
      even.neg_pow,one_pow,one_mul] using And.intro l u
  · obtain ⟨k,hk⟩ : ∃ k, N=2*k+1 := ⟨N/2,by omega⟩
    have l := mono.alternating_series_le_tendsto lim (k+1)
    have u := mono.tendsto_le_alternating_series lim k
    rw [← hk] at u
    rw [show 2*(k+1)=N+1 by omega,sum_range_succ] at l
    have odd : Odd N := Nat.not_even_iff_odd.mp (by simpa only [Nat.even_iff] using en)
    simpa only [en,ite_false,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,pw,sm,x,atanTerm,
      Rat.cast_add,Rat.cast_neg,odd.neg_pow,one_pow,neg_one_mul,sub_eq_add_neg] using And.intro l u

end NuSeal.OriginalScalar.CDF
