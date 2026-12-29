import Statement.Bounds.Anchors.SignData

/-! # Choosing a logarithmic block length with room for all labels -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem log_count (n : ℕ) : 1/2 ≤ Real.log (2+n) := by
  have hh := Real.one_sub_inv_le_log_of_pos (by positivity : (0:ℝ)<2+n)
  have hi : (2+n:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by simp)
  linarith

theorem width_lower (n : ℕ) (hu : 0 < u) :
    4 * Real.log (2+n) < (width n u:ℝ)*u^2 := by
  rw [← div_lt_iff₀ (by positivity : (0:ℝ)<u^2)]
  exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))

theorem width_room (n : ℕ) (hu : 0 < u) :
    2*(n:ℝ) < Real.exp ((width n u:ℝ)*(u^2/2)) := by
  have he := width_lower n hu
  have h : 2*Real.log (2+n) < (width n u:ℝ)*(u^2/2) := by linarith
  apply lt_trans _ (Real.exp_lt_exp.mpr h)
  rw [two_mul (Real.log _),Real.exp_add,Real.exp_log (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem width_large (n : ℕ) (hu : 0 < u) : 2 < (width n u:ℝ)*u^2 := by
  linarith [log_count n,width_lower n hu]

theorem width_upper (n : ℕ) (hu : 0 < u) (hu' : u ≤ 1) :
    (width n u:ℝ) ≤ 8 * Real.log (2+n) / u^2 := by
  have hl : 0 ≤ Real.log (2+n) := le_trans (by norm_num) (log_count n)
  have hh := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4 * Real.log (2+n) / u^2)
  unfold width
  rw [Nat.cast_add,Nat.cast_one]
  have hs : 2 ≤ 4 * Real.log (2+n) / u^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [log_count n]
  rw [show 8 * Real.log (2+n) / u^2 = 2 * (4 * Real.log (2+n)/u^2) by ring]
  linarith

end BoundaryDomains.Bounds.Anchor
