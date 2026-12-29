import Theoretical.Inverse.Clocks.Clock
import Statement.Inverse.ClockAudit.ChooseRational

/-! # A rational point with both inequalities strict below one -/

noncomputable section
namespace BoundaryDomains.Clock.Lift

open Filter Topology

variable {p q : ℕ} {a b y : ℚ}

theorem strictly_inside (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1)
    (hy : 0 < y) (h1 : y < 1) :
    ∃ r : ℚ, 0 < r ∧ r < 1 ∧ a*r^q < y ∧ y < a*r^q+b*r^(2*p) := by
  let f := fun x : ℝ => (a : ℝ)*x^q + (b : ℝ)*x^(2*p)
  have hf : Continuous f := by unfold f; fun_prop
  have hzero : f 0 = 0 := by simp [f,hq.ne',hp.ne']
  have hone : f 1 = 1 := by simp [f,← Rat.cast_add,hs]
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have h1' : (y : ℝ) < 1 := by exact_mod_cast h1
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf.continuousOn
    (show (y : ℝ) ∈ Set.Icc (f 0) (f 1) by rw [hzero,hone]; exact ⟨hy'.le,h1'.le⟩)
  have hxp : 0 < x := lt_of_le_of_ne hx.1 (fun e => by rw [← e,hzero] at hx'; linarith)
  have hxu : x < 1 := lt_of_le_of_ne hx.2 (fun e => by rw [e,hone] at hx'; linarith)
  have hgap : (a : ℝ)*x^q < y := by
    rw [← hx']
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨s,_,hsx,hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  have hslo := (tendsto_const_nhds (x := (a : ℝ)) |>.mul (hlim.pow q)).eventually
    (gt_mem_nhds hgap)
  obtain ⟨i,hlo,hup⟩ := (hslo.and (hlim.eventually (gt_mem_nhds hxu))).exists
  have hhi : (y : ℝ) < f (s i) := by
    rw [← hx']
    exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hsx i) hxp.le hq.ne') (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxp.le (hsx i).le (2*p)) (by positivity))
  refine ⟨s i,?_,?_,?_,?_⟩
  · exact_mod_cast hxp.trans (hsx i)
  · exact_mod_cast (show (s i:ℝ) < 1 from hup)
  · exact_mod_cast (show (a:ℝ)*(s i:ℝ)^q < y from hlo)
  unfold f at hhi
  exact_mod_cast hhi

end BoundaryDomains.Clock.Lift
