import Theoretical.Inverse.Continuity.LightReading
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Foundations.Tables.Amplification

/-! # Passing a small-window bound to the unrestricted score -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Filter Topology

theorem vanishing_square {x c : ℝ}
    (h : ∀ z : ℝ, 0 < z → z ≤ 1/40 → x ≤ c*z^2) : x ≤ 0 := by
  have hl : Tendsto (fun z : ℝ => c*z^2) (𝓝[>] 0) (𝓝 (c*0^2)) :=
    tendsto_const_nhds.mul ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2)
  have hh : ∀ᶠ z : ℝ in 𝓝[>] 0, x ≤ c*z^2 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/40))] with z hz ht
    exact h z hz (le_of_lt ht)
  simpa using ge_of_tendsto hl hh

theorem light_reading [Fintype W] {E : W → W → Prop} {x Q : ℝ} (hz : 0 ≤ z)
    (h : ∀ d, 0 < d → x ≤ Q - optimum F E (11*d) z) :
    x ≤ Q - envelope F E z := by
  rw [le_sub_comm]
  refine envelope_le hz fun d hd _ hp => hp.le_optimum.trans ?_
  exact (optimum_multiple F E hz hd (m := 11*d) (by positivity) (dvd_mul_left _ _)).trans
    (le_sub_comm.mp (h d hd))

end BoundaryDomains.Compiler
