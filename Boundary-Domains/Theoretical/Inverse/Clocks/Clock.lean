import Statement.Inverse.Construction.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The neutral clock. Rational choices and dyadic multiplicities -/

namespace BoundaryDomains.Clock

open Filter Topology

/-- A rational slack variable removes the need to take a rational root. -/
theorem rational_lift {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b y : ℚ} (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1)
    (hy : 0 < y) (h1 : y ≤ 1) :
    ∃ r h : ℚ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ h ∧ h ≤ 1 ∧ y = a*r^q + b*r^(2*p)*h := by
  rcases h1.eq_or_lt with rfl|h1
  · exact ⟨1,1,by decide,le_rfl,by decide,le_rfl,by simpa using hs.symm⟩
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
  have hhi : (y : ℝ) ≤ f (s i) := by
    rw [← hx']
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxp.le (hsx i).le q) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxp.le (hsx i).le (2*p)) (by positivity))
  have hr : 0 < s i := by exact_mod_cast hxp.trans (hsx i)
  have hr1 : s i < 1 := by exact_mod_cast (show (s i : ℝ) < 1 from hup)
  have hl : a*(s i)^q < y := by
    exact_mod_cast (show (a : ℝ)*(s i : ℝ)^q < y from hlo)
  have hu : y ≤ a*(s i)^q + b*(s i)^(2*p) := by unfold f at hhi; exact_mod_cast hhi
  have hd : 0 < b*(s i)^(2*p) := by positivity
  exact ⟨s i, (y-a*(s i)^q)/(b*(s i)^(2*p)),hr,hr1.le,
    div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith),
    by rw [mul_div_cancel₀ _ hd.ne']; ring⟩

theorem first_level (N : ℕ) : level N 1 = N := by simp [level]

theorem parent_level {N i : ℕ} (hi : 1 < i) (hu : i ≤ 2^N) :
    level N ((i+1)/2) = level N i + 1 := by
  have h := Nat.clog_of_one_lt (by decide : 1 < 2) hi
  rw [show i+2-1 = i+1 by omega] at h
  have h' : Nat.clog 2 i ≤ N := Nat.clog_le_of_le_pow hu
  unfold level
  omega

theorem top_level {N i : ℕ} (hi : 2^N < i) :
    level N ((i+1)/2) = 0 := by
  cases N with
  | zero => simp [level]
  | succ N =>
    rw [level,Nat.sub_eq_zero_iff_le,Nat.succ_le_iff,Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    rw [pow_succ] at hi
    omega

/-- Across 2^(N+1) spectral positions the mismatch is supported at index one.
The second half of the target spectrum is the identity. -/
theorem binary_matching (ρ : ℕ → ℝ) (h0 : ρ 0 = 1) (N : ℕ) {i : ℕ} (hi : 0 < i) :
    ρ (level N ((i+1)/2)) - (if i ≤ 2^N then ρ (level N i + 1) else 1) =
      if i = 1 then ρ N - ρ (N+1) else 0 := by
  by_cases he : i = 1
  · subst i
    simp [first_level,show 1 ≤ 2^N by exact Nat.one_le_pow N 2 (by decide)]
  rw [ite_eq_right he]
  split
  · rename_i hu
    rw [parent_level (by omega) hu,sub_self]
  · rename_i hu
    rw [top_level (lt_of_not_ge hu),h0,sub_self]

end BoundaryDomains.Clock
