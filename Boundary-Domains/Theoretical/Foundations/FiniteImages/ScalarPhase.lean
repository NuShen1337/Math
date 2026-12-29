import Theoretical.Foundations.RankObstruction.Quartic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.Round

/-! # Quantitative approximation to a circular root of the reciprocal quartic -/

noncomputable section
namespace BoundaryDomains.RootTable

open RankCost Complex

theorem circular_point :
    ∃ x : ℝ, (Complex.exp (x * I))^4 - (Complex.exp (x * I))^3 -
      (Complex.exp (x * I))^2 - Complex.exp (x * I) + 1 = 0 := by
  let x : ℝ := (1-Real.sqrt 13)/4
  have hp := Real.sqrt_nonneg 13
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have hx : -1 ≤ x ∧ x ≤ 1 := by unfold x; constructor <;> nlinarith
  let t := Real.arccos x
  let z := Complex.exp (t * I)
  have he : z + z⁻¹ = smallTrace := by
    change Complex.exp (t * I) + (Complex.exp (t * I))⁻¹ = _
    rw [← Complex.exp_neg,← neg_mul,← Complex.two_cos,← Complex.ofReal_cos]
    have hc : Real.cos t = x := Real.cos_arccos hx.1 hx.2
    rw [hc]
    simp only [x,smallTrace,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hq : z^2 - smallTrace*z + 1 = 0 := by
    rw [← he,add_mul,inv_mul_cancel₀ hz]
    ring
  have ht : smallTrace^2 - smallTrace - 3 = 0 := by
    have hh : (Real.sqrt 13 : ℂ)^2 = 13 := by exact_mod_cast hs
    unfold smallTrace
    linear_combination hh/4
  refine ⟨t,?_⟩
  change z^4-z^3-z^2-z+1=0
  linear_combination (z^2+(smallTrace-1)*z+1)*hq+z^2*ht

theorem circle_unit (x : ℝ) : Complex.exp (x * I) ∈ unitary ℂ := by
  have h : Complex.exp (x * I) * star (Complex.exp (x * I)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  exact ⟨(mul_comm _ _).trans h,h⟩

theorem chord_bound (x y : ℝ) :
    ‖Complex.exp (x * I) - Complex.exp (y * I)‖ ≤ |x-y| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y)
  have hmul : Complex.exp (x * I) - Complex.exp (y * I) =
      (Complex.exp (I * ((x-y : ℝ) : ℂ)) - 1)*Complex.exp (y * I) := by
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [hmul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact h

theorem angle_round (x : ℝ) (m : ℕ) (hm : 0 < m) :
    ∃ y : ℝ, (Complex.exp (y * I))^m = 1 ∧ |y-x| ≤ Real.pi/(m:ℝ) := by
  let t := x*m/(2*Real.pi)
  let k := round t
  let y := (k:ℝ)*(2*Real.pi)/m
  have hp := Real.pi_pos
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨y,?_,?_⟩
  · rw [← Complex.exp_nat_mul]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨k,?_⟩
    unfold y
    push_cast
    have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  have e : y-x = ((k:ℝ)-t)*(2*Real.pi/m) := by
    unfold y t
    field_simp
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi/(m:ℝ)),abs_sub_comm]
  calc
    _ ≤ (1/2)*(2*Real.pi/m) := mul_le_mul_of_nonneg_right (abs_sub_round t) (by positivity)
    _ = _ := by ring

theorem unit_power_diff {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ (n:ℝ)*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x^(n+1)-y^(n+1)=(x^n-y^n)*x+y^n*(x-y) := by ring
    rw [h,Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,hx,hy,one_pow,mul_one,one_mul]
    exact add_le_add_left ih _

theorem small_scalar (m : ℕ) (hm : 0 < m) :
    ∃ ξ : unitary ℂ, ξ^m=1 ∧
      ‖ξ.val^4-ξ.val^3-ξ.val^2-ξ.val+1‖ ≤ 10*Real.pi/m := by
  obtain ⟨x,hx⟩ := circular_point
  obtain ⟨y,hy,hd⟩ := angle_round x m hm
  let u := Complex.exp (y*I)
  let v := Complex.exp (x*I)
  refine ⟨⟨u,circle_unit y⟩,?_,?_⟩
  · apply Subtype.ext
    simpa [u] using hy
  have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hv : ‖v‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hdiff : ‖u-v‖ ≤ Real.pi/m := (chord_bound y x).trans hd
  have hh : u^4-u^3-u^2-u+1 = (u^4-v^4)-(u^3-v^3)-(u^2-v^2)-(u-v) := by
    change v^4-v^3-v^2-v+1=0 at hx
    linear_combination hx
  change ‖u^4-u^3-u^2-u+1‖ ≤ _
  rw [hh]
  have h := norm_sub_le ((u^4-v^4)-(u^3-v^3)-(u^2-v^2)) (u-v)
  have h' := norm_sub_le ((u^4-v^4)-(u^3-v^3)) (u^2-v^2)
  have h'' := norm_sub_le (u^4-v^4) (u^3-v^3)
  rw [mul_div_assoc]
  have a := unit_power_diff hu hv 4
  have b := unit_power_diff hu hv 3
  have c := unit_power_diff hu hv 2
  norm_num at a b c
  linarith

end BoundaryDomains.RootTable
