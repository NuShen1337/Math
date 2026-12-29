import Theoretical.Bounds.Heights.Regularization

/-! # Fixed and moving thresholds for the log determinant -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

theorem right_zero : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem pointwise (hx : 0 ≤ x) :
    Tendsto (fun s => kernel s x) (𝓝[>] 0) (𝓝 (if x ≤ 0 then 1 else 0)) := by
  split
  · rename_i h
    rw [le_antisymm h hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (at_zero hs).symm
  · rename_i h
    have hp := lt_of_not_ge h
    have e : Tendsto (fun s => (x+2*s)/(x+s)) (𝓝[>] 0) (𝓝 1) := by
      simpa [hp.ne'] using! ((right_zero.const_mul 2).const_add x).div
        (right_zero.const_add x) (by linarith)
    simpa [kernel] using! (e.log one_ne_zero).div_const (log 2)

theorem fixed (a : Spectrum) :
    Tendsto (fun s => potential s a) (𝓝[>] 0) (𝓝 (mass 0 a)) :=
  (tendsto_finsetSum _ (fun i _ => pointwise (a.nonneg i))).div_const _

theorem small_kernel :
    Tendsto (fun s => kernel s (s^2)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => (s+2)/(s+1)) (𝓝[>] 0) (𝓝 2) := by
    simpa using! (right_zero.add_const 2).div (right_zero.add_const 1) (by norm_num)
  have hu := (h.log (by norm_num)).div_const (log 2)
  rw [div_self log_two.ne'] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  unfold kernel
  rw [show (s^2+2*s)/(s^2+s) = (s+2)/(s+1) by field_simp]

theorem large_kernel :
    Tendsto (fun s => kernel s (√s)) (𝓝[>] 0) (𝓝 0) := by
  have hr := right_zero.sqrt
  rw [sqrt_zero] at hr
  have h : Tendsto (fun s : ℝ => (1+2*√s)/(1+√s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using! ((hr.const_mul 2).const_add 1).div (hr.const_add 1) (by norm_num)
  have hu := (h.log one_ne_zero).div_const (log 2)
  rw [log_one,zero_div] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have hp := sqrt_pos.mpr hs
  have he : (√s+2*s)/(√s+s) = (1+2*√s)/(1+√s) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    nlinarith [sq_sqrt hs.le]
  rw [kernel,he]

end BoundaryDomains.Bounds.LogPotential
